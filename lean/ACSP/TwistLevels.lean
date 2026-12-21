import Mathlib.NumberTheory.Padics.PadicNumbers
import ACSP.ChosenPlaces
import ACSP.PositiveTwist

/-!
# All auxiliary primes for one conjugating quaternion

The finite exceptional set and the allowed degree-one primes
may depend on the quaternion and both spaces. The resulting
ramification set and t are independent of the depth.
-/
namespace ACSP.Balls
open Topology NumberField IsDedekindDomain Filter TwoLines Matrix ClassSet
open scoped Matrix
noncomputable section

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    [IsGalois F Ω] [IsAlgClosed Ω] [CharZero Ω]
    {ε : TwoLines.Quadratic Gal(Ω/F)} {frob : Place F → Gal(Ω/F)}
    {good S₀ : Set (Place F)} {prime : Place F → ℕ}
    {Y : Place F → Type} [∀ q, Group (Y q)] {loc : ∀ q, Y q →* Gal(Ω/F)}
    {wild : ∀ q, Subgroup (Y q)} {I : Place F → Subgroup Gal(Ω/F)}
    {E : Place F → Type} [∀ q, NontriviallyNormedField (E q)]
    [∀ q, CharZero (E q)] [∀ q, CompleteSpace (E q)]
    {N : Type} [CommGroup N] {δ : Fˣ →* N} {π : ∀ q, N →* (E q)ˣ}

variable {Q : Type} {place : Q → Place F}

variable {A T k K : Type} [Group A] [Group T] [Group K] [Field k]
    [TopologicalSpace T] [IsTopologicalGroup T] [TopologicalSpace A] [IsTopologicalGroup A]
    {Δ : Subgroup T} {Γ : Subgroup A} {e : T →* A} {s : N →* A} {ν : A →* N}
    {P : Q → Type} [∀ q, NontriviallyNormedField (P q)] [∀ q, CharZero (P q)]
    [∀ q, ProperSpace (P q)] [∀ q, TotallyDisconnectedSpace (P q)]
    {D : ∀ q, Local k T (P q)} {C : Counting Q} {S : Set Q}
    {W Z : Submodule k (T → k)} {j : K →* T} {θ : T ≃* T} {f : ℕ}
    {M : (Gal(Ω/F) →* GL (Fin 2) k) → Prop}


/-- The local reciprocity step uses units of ℤ_p at the chosen auxiliary place. -/
def DegreeOneAt (q : Place F) (p : ℕ) : Prop :=
  ∃ (_ : Fact p.Prime) (e : q.adicCompletion F ≃+* ℚ_[p]), Continuous e ∧ Continuous e.symm

structure TwistLevels (a : Fˣ) (ε : TwoLines.Quadratic Gal(Ω/F))
    (δ : Fˣ →* N) (π : ∀ q, N →* (E q)ˣ) (e : T →* A) (ν : A →* N)
    (Γ : Subgroup A) (Δ : Subgroup T) (s : N →* A) (j : K →* T)
    (W Z : Submodule k (T → k)) (θ : T ≃* T) (f : ℕ)
    (place : Q → Place F) (frob : Place F → Gal(Ω/F)) (D : ∀ q, Local k T (P q))
    (prime : Place F → ℕ) (I : Place F → Subgroup Gal(Ω/F))
    (loc : ∀ q, Y q →* Gal(Ω/F)) (wild : ∀ q, Subgroup (Y q))
    (M : (Gal(Ω/F) →* GL (Fin 2) k) → Prop) where
  exceptional : Set (Place F)
  bad : exceptional.Finite
  values : UnramifiedValues I exceptional
  inertia : ∀ q, I q ≤ (loc q).range
  good : Set (Place F)
  dense : DegreeOneDense frob good prime
  degree : ∀ q ∈ good, DegreeOneAt q (prime q)
  odd : ∀ q ∈ good, prime q ≠ 2
  action : ∀ q ∈ good, OddFrobenius (loc q) (I q) (frob q) a
  emb : ∀ q ∈ good, LocalEmbedding (loc q) (E q)
  base : ∀ q, ∀ h : q ∈ good, ∀ b : Fˣ, (π q (δ b)).val = (emb q h).base b.val
  input : ∀ L : ChoiceOfPlaces (M := fun q => (E q)ˣ) exceptional good prime ε loc
      (fun q => (π q).comp δ),
    AtChoices (E := E) δ π e ν Γ Δ s j W Z θ f place frob D I wild M L

def LargeAtPrime (ε : TwoLines.Quadratic Gal(Ω/F)) (prime : Place F → ℕ)
    (I : Place F → Subgroup Gal(Ω/F)) (loc : ∀ q, Y q →* Gal(Ω/F))
    (wild : ∀ q, Subgroup (Y q)) (M : (Gal(Ω/F) →* GL (Fin 2) k) → Prop) : Prop :=
  ∃ (S : Set (Place F)) (t : Place F), S.Finite ∧ t ∈ S ∧ prime t ≠ 2 ∧
    DegreeOneAt t (prime t) ∧ (∀ q ∈ S, q ≠ t → prime q ≠ prime t) ∧ (∀ g, ε (loc t g) = 1) ∧
    Unbounded ε (outside I S) (loc t) (wild t) M

theorem Paired.large_at_prime [CharP k 2] [IsAlgClosed k] {a : Fˣ}
    (pair : Paired j W Z) (le : W ≤ functions k Δ) (lz : Z ≤ functions k Δ)
    (tw : ∀ z, z ∈ Z ↔ ∃ w ∈ W, z = fun a => w (θ a)^(2^f : ℕ))
    (many : C.Positive (Pairs D θ f W Z ∩ S))
    (inj : Function.Injective place) (ch : C.Chebotarev (fun q => frob (place q)))
    (root : RootCharacter ε a) (lc : IsLocallyConstant ε)
    (H : TwistLevels (E := E) a ε δ π e ν Γ Δ s j W Z θ f place frob D prime I loc wild M) :
    LargeAtPrime ε prime I loc wild M := by
  have fix : SquareFrob (M := fun q => (E q)ˣ) frob H.good (fun q => (π q).comp δ) := by
    intro q hq b sq
    apply (H.emb q hq).fixes (H.action q hq).lift
    rw [← H.base q hq b]
    exact sq.map (Units.coeHom _)
  obtain ⟨L,large⟩ := pair.auxiliary le lz tw many inj ch H.dense lc H.bad H.values fix
    H.inertia (fun q h => (H.action q h).lift)
    (fun q h => (H.action q h).split root lc) H.input
  refine ⟨L.bad,L.t.val,(H.bad.union L.finite).union L.fin,Or.inr L.t.property,
    H.odd _ (L.sub L.t.property),H.degree _ (L.sub L.t.property),?_,L.split _ L.t.property,large⟩
  rintro q (hq|hq) ne
  · exact fun eq => L.fresh ⟨q,hq,eq⟩
  exact L.unique q hq ne

end
end ACSP.Balls
