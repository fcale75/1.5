import ACSP.PrescribedLift
import ACSP.ResidualTrace

/-!
# The characteristic-zero system at one choice of depths

The same index of the classical eigenbasis supplies the Galois
representation, the vanishing traces and every local character.
The trace matrix at each prescribed place is split regular.
-/
namespace ACSP.Balls
open ClassSet Sp.Line Matrix OddDivision
noncomputable section
variable {A T k G Q J K N : Type} [Group A] [Group T] [Field k] [Group G] [Group K]
    [CommGroup N] [TopologicalSpace G] [TopologicalSpace T] [TopologicalSpace A]
    [IsTopologicalGroup A] {Δ : Subgroup T} {Γ U V : Subgroup A} {e : T →* A}
    {S : Q → Finset A} {frob : Q → G}

structure Good {P : Type} [NontriviallyNormedField P] [CharZero P]
    [ProperSpace P] [TotallyDisconnectedSpace P] (e : T →* A) (Δ : Subgroup T)
    (Γ U : Subgroup A) (S : Q → Finset A) (q : Q) (D : Local k T P) where
  C : SplitCoordinate e D.i D.d.O
  ap : Approximation e D.i Δ Γ
  cont : Continuous (fun r : P => e (D.i (n r)))
  level : ∀ u ∈ U, Even (C.ord u)
  odd : ∀ h ∈ S q, ¬Even (C.ord h)
  even : ∀ r, r ≠ q → ∀ h ∈ S r, Even (C.ord h)

variable {W Z : Submodule k (T → k)} {j : K →* T} {R L : Subgroup T}
    {v : J → OddPlace T k Δ} {m : J → ℕ} {z : T → k} {ν : A →* N}
    {P : Q → Type} [∀ q, NontriviallyNormedField (P q)] [∀ q, CharZero (P q)]
    [∀ q, ProperSpace (P q)] [∀ q, TotallyDisconnectedSpace (P q)]

theorem Prescribed.system [CharP k 2] [IsAlgClosed k] [CompactSpace G]
    (hz : Prescribed j Δ R v m W Z z) (H : TraceBasis k Γ U S frob)
    (lev : Level e ν Γ U V Δ L) (period : L ≤ periods z) (op : IsOpen (U : Set A))
    (norm : ∀ h : Principal v m, e h.element ∈ Subgroup.normalizer (U : Set A))
    (lam : H.I → Principal v m → order H.K)
    (joint : H.Joint (fun h => e h.element) lam)
    (t : J) (good : Set Q) (D : ∀ q, Local k T (P q))
    (places : ∀ q ∈ good, Good e Δ Γ U S q (D q))
    (spec : ∀ q ∈ good, EvenSpectrum (D q).i (D q).ψ (D q).d.O z)
    (apart : ∀ q ∈ good, ∀ d ∈ S q, ∀ g, Commute d (e ((v t).i g))) :
    ∃ i : H.I, Finite (H.residual i).range ∧
      (∀ q ∈ good, (H.residual i (frob q)).val.trace = 0) ∧
      (∀ l, ∃ M, SplitRegular M ∧ ∀ X g (hg : (v l).Level (m l) X g),
        H.σ (lam i ⟨l,X,g,hg⟩) = ((v l).ψ ((M * X.map (v l).red).trace) : k)) ∧
      (∀ l, ∃ X g, (v l).Level (m l) X g ∧
        ClassSet.translate H.K Γ U (e ((v l).i g)) (H.B i) ≠ H.B i) := by
  obtain ⟨x,ex⟩ := ClassSet.extend lev z hz.1.2 (fun w hw => period hw)
  choose M reg char using hz.2.2.2.1
  have kill (q : Q) (hq : q ∈ good) : neighbors k (S q) x = 0 := by
    let F := places q hq
    exact inert_comparison H q (D q).d F.C F.ap ex op F.cont F.level (spec q hq)
      (D q).nonzero (D q).lim F.odd F.even (v t) (reg t) (char t)
      (fun X g h => norm ⟨t,X,g,h⟩) (apart q hq)
  obtain ⟨i,zero,eq⟩ := Principal.select H ex hz.2.1 good kill M char norm lam joint
  refine ⟨i,H.residual_finite i,fun q h => (H.residual_trace i q).trans (zero q h),
    fun l => ⟨M l,reg l,fun X g h => eq ⟨l,X,g,h⟩⟩,?_⟩
  intro l
  obtain ⟨X,g,hg,ne⟩ := (v l).detected (reg l) (m l)
  let h : Principal v m := ⟨l,X,g,hg⟩
  refine ⟨X,g,hg,fun fix => ?_⟩
  have sc : (lam i h).val • H.B i = (1:H.K) • H.B i :=
    (joint i h).symm.trans (fix.trans (one_smul _ _).symm)
  have one : lam i h = 1 := Subtype.ext (smul_left_injective H.K (H.B.ne_zero i) sc)
  exact ne (Units.ext ((eq h).symm.trans (by rw [one,map_one,Units.val_one])))

end
end ACSP.Balls
