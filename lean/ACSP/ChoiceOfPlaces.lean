import ACSP.AuxiliaryPlaces

/-!
# The choice of the primes and the unbounded family

The local and classical inputs are required only at good places
satisfying the splitting and residue characteristic conditions.
Separation of quadratic characters is a conclusion of the prime
selection, independent of those inputs.
-/
namespace ACSP.Balls
open NumberField IsDedekindDomain Filter TwoLines

noncomputable section

abbrev Place (F : Type) [Field F] [NumberField F] := HeightOneSpectrum (𝓞 F)

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    [IsGalois F Ω] [IsAlgClosed Ω] [CharZero Ω]
    {ε : TwoLines.Quadratic Gal(Ω/F)} {frob : Place F → Gal(Ω/F)}
    {good S₀ : Set (Place F)} {prime : Place F → ℕ}
    {Y : Place F → Type} [∀ q, Group (Y q)] {loc : ∀ q, Y q →* Gal(Ω/F)}
    {wild : ∀ q, Subgroup (Y q)} {I : Place F → Subgroup Gal(Ω/F)}
    {M : Place F → Type} [∀ q, CommGroup (M q)] {res : ∀ q, Fˣ →* M q}

structure ChoiceOfPlaces (S₀ good : Set (Place F)) (prime : Place F → ℕ)
    (ε : TwoLines.Quadratic Gal(Ω/F)) (loc : ∀ q, Y q →* Gal(Ω/F))
    (res : ∀ q, Fˣ →* M q) where
  B : Set (Place F)
  finite : B.Finite
  tests : SquareTests res B
  extra : B ⊆ good \ S₀
  D : Set (Place F)
  fin : D.Finite
  sub : D ⊆ good
  disj : Disjoint D (S₀ ∪ B)
  split : ∀ q ∈ D, ∀ g, ε (loc q g) = 1
  t : D
  fresh : prime t.val ∉ prime '' (S₀ ∪ B)
  unique : ∀ q ∈ D, q ≠ t.val → prime q ≠ prime t.val

variable {Q : Type} {place : Q → Place F}

def ChoiceOfPlaces.bad (L : ChoiceOfPlaces S₀ good prime ε loc res) :=
  (S₀ ∪ L.B) ∪ L.D

def ChoiceOfPlaces.away (L : ChoiceOfPlaces S₀ good prime ε loc res)
    (place : Q → Place F) := {q | place q ∉ L.bad}

theorem choose_places (dense : DegreeOneDense frob good prime)
    (lc : IsLocallyConstant ε) (bad : S₀.Finite)
    (values : UnramifiedValues I S₀) (fix : SquareFrob frob good res)
    (localInertia : ∀ q, I q ≤ (loc q).range)
    (localFrob : ∀ q ∈ good, frob q ∈ (loc q).range)
    (unram : ∀ q ∈ good, ε (frob q) = 1 → ∀ g, ε (loc q g) = 1) :
    ∃ L : ChoiceOfPlaces S₀ good prime ε loc res,
      Separates ε (outside I L.bad) (fun q : L.D => loc q.val) := by
  obtain ⟨B,fb,hb,test,D,fd,hd,disj,split,sep,t,ht,fresh,unique⟩ :=
    dense.auxiliary lc bad values fix localInertia localFrob unram
  exact ⟨⟨B,fb,test,hb,D,fd,hd,disj,split,⟨t,ht⟩,fresh,unique⟩,sep⟩


end
end ACSP.Balls
