import ACSP.PairedLevels
import ACSP.ChoiceOfPlaces
import Mathlib.FieldTheory.Galois.Profinite

/-!
# The choice of the primes and the unbounded family

The local and classical inputs are required only at good places
satisfying the splitting and residue characteristic conditions.
Separation of quadratic characters is a conclusion of the prime
selection, independent of those inputs.
-/
namespace ACSP.Balls
open NumberField IsDedekindDomain Filter TwoLines Matrix ClassSet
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

def AtChoices (δ : Fˣ →* N) (π : ∀ q, N →* (E q)ˣ) (e : T →* A) (ν : A →* N)
    (Γ : Subgroup A) (Δ : Subgroup T)
    (s : N →* A) (j : K →* T) (W Z : Submodule k (T → k)) (θ : T ≃* T) (f : ℕ)
    (place : Q → Place F) (frob : Place F → Gal(Ω/F)) (D : ∀ q, Local k T (P q))
    (I : Place F → Subgroup Gal(Ω/F)) (wild : ∀ q, Subgroup (Y q))
    (M : (Gal(Ω/F) →* GL (Fin 2) k) → Prop)
    (L : ChoiceOfPlaces (M := fun q => (E q)ˣ) S₀ good prime ε loc (fun q => (π q).comp δ)) : Prop :=
  ∃ (supp : Subgroup T) (v : L.D → OddPlace T k Δ), Nonempty (SplitSet j supp v W θ f) ∧
    (∀ᶠ q in cofinite, ∀ a ∈ supp, ∀ g, Commute ((D q).i g) a) ∧
    Nonempty (DefiniteLevels (E := E) (Y := fun q : L.D => Y q.val)
      (P := fun q : L.away place => P q.val) e ν Γ Δ δ s π L.B j supp v L.t W Z
      (fun q : L.away place => frob (place q.val)) (fun q : L.away place => D q.val)
      (outside I L.bad) (fun q : L.D => loc q.val) (fun q : L.D => wild q.val) M)

theorem Paired.auxiliary [CharP k 2] [IsAlgClosed k]
    (pair : Paired j W Z) (le : W ≤ functions k Δ) (lz : Z ≤ functions k Δ)
    (tw : ∀ z, z ∈ Z ↔ ∃ w ∈ W, z = fun a => w (θ a)^(2^f : ℕ))
    (many : C.Positive (Pairs D θ f W Z ∩ S))
    (inj : Function.Injective place) (ch : C.Chebotarev (fun q => frob (place q)))
    (dense : DegreeOneDense frob good prime) (lc : IsLocallyConstant ε)
    (bad : S₀.Finite) (values : UnramifiedValues I S₀)
    (fix : SquareFrob (M := fun q => (E q)ˣ) frob good (fun q => (π q).comp δ))
    (localInertia : ∀ q, I q ≤ (loc q).range)
    (localFrob : ∀ q ∈ good, frob q ∈ (loc q).range)
    (unram : ∀ q ∈ good, ε (frob q) = 1 → ∀ g, ε (loc q g) = 1)
    (data : ∀ L : ChoiceOfPlaces (M := fun q => (E q)ˣ) S₀ good prime ε loc (fun q => (π q).comp δ),
      AtChoices (E := E) δ π e ν Γ Δ s j W Z θ f place frob D I wild M L) :
    ∃ L : ChoiceOfPlaces (M := fun q => (E q)ˣ) S₀ good prime ε loc (fun q => (π q).comp δ),
      Unbounded ε (outside I L.bad) (loc L.t.val) (wild L.t.val) M := by
  obtain ⟨L,sep⟩ := choose_places dense lc bad values fix localInertia localFrob unram
  obtain ⟨supp,v,⟨split⟩,apart,⟨levels⟩⟩ := data L
  let _ := L.fin.fintype
  have fin : (L.away place)ᶜ.Finite := by
    have small : L.bad.Finite := (bad.union L.finite).union L.fin
    exact (small.preimage inj.injOn).subset (fun q h => not_not.mp h)
  exact ⟨L,pair.unbounded (loc := fun q : L.D => loc q.val) (wild := fun q : L.D => wild q.val)
    (t := L.t) le lz tw split ch sep many apart fin levels⟩

end
end ACSP.Balls
