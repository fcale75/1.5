import ACSP.SquareFrob

/-!
# The two choices of auxiliary places

First enlarge S by the tests for even square classes. Then, for
this enlarged S, separate the unramified characters and adjoin
the place t. None of these choices depends on the depths.
-/
namespace ACSP.TwoLines
open NumberField IsDedekindDomain SquareClasses
noncomputable section

theorem DegreeOneDense.remove {Q G : Type} [Group G] [TopologicalSpace G]
    {frob : Q → G} {good : Set Q} {prime : Q → ℕ}
    (dense : DegreeOneDense frob good prime) {S : Set Q} (fin : S.Finite) :
    DegreeOneDense frob (good \ S) prime := by
  intro A hA
  apply (dense (A ∪ prime '' S) (hA.union (fin.image prime))).mono
  rintro g ⟨q,hq,h,conj⟩
  exact ⟨q,⟨hq,fun e => h (.inr ⟨q,e,rfl⟩)⟩,fun e => h (.inl e),conj⟩

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    [CharZero Ω] [IsAlgClosed Ω] [IsGalois K Ω]

variable {ε : Quadratic Gal(Ω/K)} {frob : HeightOneSpectrum (𝓞 K) → Gal(Ω/K)}
    {good : Set (HeightOneSpectrum (𝓞 K))} {prime : HeightOneSpectrum (𝓞 K) → ℕ}
    {M : HeightOneSpectrum (𝓞 K) → Type} [∀ q, CommGroup (M q)] {loc : ∀ q, Kˣ →* M q}
    {W : HeightOneSpectrum (𝓞 K) → Type} [∀ q, Group (W q)] {j : ∀ q, W q →* Gal(Ω/K)}
    {S₀ : Set (HeightOneSpectrum (𝓞 K))} {I : HeightOneSpectrum (𝓞 K) → Subgroup Gal(Ω/K)}

theorem DegreeOneDense.auxiliary (dense : DegreeOneDense frob good prime)
    (lc : IsLocallyConstant ε) (bad : S₀.Finite)
    (values : UnramifiedValues I S₀) (fix : SquareFrob frob good loc)
    (localInertia : ∀ q, I q ≤ (j q).range)
    (localFrob : ∀ q ∈ good, frob q ∈ (j q).range)
    (unram : ∀ q ∈ good, ε (frob q) = 1 → ∀ g, ε (j q g) = 1) :
    ∃ B : Set (HeightOneSpectrum (𝓞 K)), B.Finite ∧ B ⊆ good \ S₀ ∧ SquareTests loc B ∧
      ∃ D : Set (HeightOneSpectrum (𝓞 K)), D.Finite ∧ D ⊆ good ∧ Disjoint D (S₀ ∪ B) ∧
        (∀ q ∈ D, ∀ g, ε (j q g) = 1) ∧
        Separates ε (outside I ((S₀ ∪ B) ∪ D)) (fun q : D => j q.val) ∧
        ∃ t ∈ D, prime t ∉ prime '' (S₀ ∪ B) ∧ ∀ q ∈ D, q ≠ t → prime q ≠ prime t := by
  obtain ⟨B,fin,sub,test⟩ := (dense.remove bad).tests (loc := loc)
    (fun q h => fix q h.1)
  have small := bad.union fin
  have finite := finite_quadratic_list (I := I) small
    (fun v h => values v (fun e => h (.inl e)))
  obtain ⟨D,f,s,d,pair,sep,t⟩ := (dense.remove small).select lc finite small
    Set.disjoint_sdiff_left localInertia (fun q h => localFrob q h.1)
    (fun q h => unram q h.1)
  exact ⟨B,fin,sub,test,D,f,fun q h => (s h).1,d,pair,sep,t⟩

end
end ACSP.TwoLines
