import ACSP.ParityDivision
import ACSP.ParitySplit

/-!
# Ramification and the parity of the local degree

The local degree is the residue degree times the valuation of two.
In the division case the comparison is required for the units of
the order for which the radicand is a square. The proof constructs
one such unit when the degree is even.
-/
namespace ACSP.Balls
open Topology NumberField IsDedekindDomain Filter TwoLines Matrix ClassSet
open IsDiscreteValuationRing
open scoped Matrix
noncomputable section

variable {Q T k : Type} [Group T] [Field k] [TopologicalSpace T] [IsTopologicalGroup T]
    {P : Q → Type} [∀ q, NontriviallyNormedField (P q)] [∀ q, CharZero (P q)]
    [∀ q, ProperSpace (P q)] [∀ q, TotallyDisconnectedSpace (P q)]

inductive AtTwo (F B : Type) [Field F] [NumberField F] [DivisionRing B]
    (C : Counting Q) (D : ∀ q, Local k T (P q)) (Δ : Subgroup T)
    (division : Prop) (degree : ℕ) : Prop where
  | arithmetic {Ω : Type} [Field Ω] [Algebra F Ω] [IsGalois F Ω] [IsAlgClosed Ω] [CharZero Ω]
    {frob : Place F → Gal(Ω/F)} {prime : Place F → ℕ} {place : Q → Place F}
    {Y : Place F → Type} [∀ q, Group (Y q)] {loc : ∀ q, Y q →* Gal(Ω/F)}
    {wild : ∀ q, Subgroup (Y q)} {I : Place F → Subgroup Gal(Ω/F)}
    {E : Place F → Type} [∀ q, NontriviallyNormedField (E q)]
    [∀ q, CharZero (E q)] [∀ q, CompleteSpace (E q)]
    {N : Type} [CommGroup N] {δ : Fˣ →* N} {π : ∀ q, N →* (E q)ˣ}
    {A K : Type} [Group A] [Group K] [TopologicalSpace A] [IsTopologicalGroup A]
    {Γ : Subgroup A} {e : T →* A} {s : N →* A} {ν : A →* N}
    {j : K →* T} {f : ℕ} {X H L G : Type} [TopologicalSpace X]
    [NontriviallyNormedField H] [CharZero H] [CompleteSpace H]
    [TopologicalSpace K] [CompactSpace K] [Group L] [Group G] [Group.IsPerfect G]
    {r : B → X} {nr : X → H} {a : Bˣ → Fˣ} {θ₀ : Bˣ → T ≃* T} {p : K →* L} {i : G →* T}
    {R Y₂ : Type} [Group Y₂] [TopologicalSpace Y₂]
    [CommRing R] [CharZero R] [IsDomain R] [IsDiscreteValuationRing R]
    {j₂ : Y₂ →* Gal(Ω/F)} {L₂ : LocalEmbedding j₂ H}
    (det : ∀ β, L₂.base (a β).val = -((2:H)^f * nr (r β)))
    (deg : degree = f * (addVal R 2).toNat)
    (branch :
      (¬ division ∧ ∃ (S₂ : Type) (_ : CommRing S₂) (_ : Algebra R S₂) (_ : IsDomain S₂)
        (_ : IsDiscreteValuationRing S₂) (_ : Algebra R L₂.L)
        (τ : Y₂ →* (L₂.L ≃ₐ[R] L₂.L)) (x : X) (U : Set X),
        (∀ g z, τ g z = L₂.τ g z) ∧ Nonempty (RootOrder S₂ τ f) ∧
        Continuous j₂ ∧ IntegerRings τ ∧ nr x = 1 ∧
        Nonempty (ParityInput (E := E) C D δ π e ν Γ Δ s j p i place frob prime I loc wild
          r nr x U f a θ₀ (HasModel τ j₂))) ∨
      (division ∧ ∃ (ι : R →+* H) (V : Set X),
        (∀ u : Rˣ, ∃ x ∈ V, nr x = ι u.val) ∧
        (∀ x ∈ V, IsSquare (-((2:H)^f * nr x)) → ∃ U,
          Nonempty (ParityInput (E := E) C D δ π e ν Γ Δ s j p i place frob prime I loc wild
            r nr x U f a θ₀ (TraceZero j₂))) ∧
        ∀ β ε, RootCharacter ε (a β) →
          IsLocallyConstant ε → ∀ S : Set (Place F), S.Finite → ∀ t ∈ S, prime t ≠ 2 → DegreeOneAt t (prime t) →
          (∀ q ∈ S, q ≠ t → prime q ≠ prime t) →
          ∀ (split : ∀ g, ε (loc t g) = 1) (atR : ∀ g, ε (j₂ g) = 1),
            WildBound k (outside I S) (wild t) split atR)) :
    AtTwo F B C D Δ division degree

variable {F B : Type} [Field F] [NumberField F] [DivisionRing B]
    {C : Counting Q} {D : ∀ q, Local k T (P q)} {Δ : Subgroup T}
    {division : Prop} {degree : ℕ} [CharP k 2] [IsAlgClosed k]

set_option maxHeartbeats 800000 in
theorem HasBall.parity (hb : HasBall C D Δ) (input : AtTwo F B C D Δ division degree) :
    division ↔ Odd degree := by
  cases input with
  | arithmetic det deg branch =>
    rename_i L₂
    rw [deg]
    rcases branch with ⟨no,S,_,_,_,_,_,τ,x,U,same,⟨O⟩,ct,rings,one,⟨data⟩⟩ |
      ⟨yes,ι,V,onto,models,law⟩
    · refine ⟨fun h => (no h).elim,fun odd => False.elim ?_⟩
      exact data.split_case L₂ τ same O odd ct rings one det hb
    · refine ⟨fun _ => ?_,fun _ => yes⟩
      by_contra h
      obtain ⟨x,hx,sq⟩ := initial_norm ι _ V onto _ (Nat.not_odd_iff_even.mp h)
      obtain ⟨U,⟨data⟩⟩ := models x hx sq
      exact data.division_case L₂ sq det (fun β _ => law β) hb

end
end ACSP.Balls
