import ACSP.PairExtension
import ACSP.DefiniteNorm

/-!
# Selecting a rational quaternion subalgebra by one local condition

The two entries of the point and its first diagonal coefficient are
tested at the chosen finite place. Every admissible rational point
then belongs to a quaternionic plane defined over the ground field.
-/
namespace ACSP.Cayley.Composition
open QuaternionAlgebra Hermitian Filter Topology
open scoped Quaternion
noncomputable section
variable {F O K A : Type} [Field F] [CharZero F] [NonAssocRing O] [Module F O]
    [StarRing O] [Nontrivial O] [IsScalarTower F O O] [SMulCommClass F O O]
    [NontriviallyNormedField K] [CompleteSpace K] [CharZero K] [NonAssocRing A]
    [Module K A] [StarRing A] [Nontrivial A] [IsScalarTower K A A] [SMulCommClass K A A]
    {C : Composition F O} {D : Composition K A} {σ : F →+* K}

/-- The local condition implies both rational division and division over K. -/
structure Subplane (C : Composition F O) (σ : F →+* K) extends C.Pair where
  fst : C.norm i ≠ 0
  snd : C.norm j ≠ 0
  division : NoZeroDivisors ℍ[K,σ toPair.a,σ toPair.b]

namespace Subplane
variable (P : Subplane C σ)

omit [Nontrivial O] [IsScalarTower F O O] [SMulCommClass F O O] [CharZero F]
  [CompleteSpace K] [CharZero K] in
theorem global : NoZeroDivisors ℍ[F,P.toPair.a,P.toPair.b] :=
  P.toPair.global_division σ P.division

abbrev algebra := ℍ[F,P.toPair.a,P.toPair.b]

@[instance_reducible] def ring : DivisionRing P.algebra := by
  have := P.global
  exact P.toPair.divisionRing

attribute [local instance] ring

omit [Nontrivial O] [IsScalarTower F O O] [SMulCommClass F O O] [CharZero F]
  [CompleteSpace K] [CharZero K] in
theorem definite (positive : ∀ τ : F →+* ℝ, ∀ z, C.norm z ≠ 0 → 0 < τ (C.norm z)) :
    P.toPair.model.definite := by
  intro τ
  change τ (-C.norm P.i) < 0 ∧ τ (-C.norm P.j) < 0
  rw [map_neg,map_neg]
  exact ⟨neg_neg_of_pos (positive τ _ P.fst),neg_neg_of_pos (positive τ _ P.snd)⟩

end Subplane

variable [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul K A]

theorem select {Γ B : Type} [TopologicalSpace B] [One B] (ρ : Γ → B)
    (e : Extension C D σ) (cr : Continuous D.re) (cn : Continuous D.norm)
    {f : B → A × A} (ct : Continuous f) (openAt : 𝓝 ((0,0) : A × A) ≤ map f (𝓝 1))
    {δ : B → K} (cd : Continuous δ) (nd : δ 1 ≠ 0) {x y : A} (h : D.division x y)
    {p : Γ → Matrix (Fin 3) (Fin 3) O} {d : Γ → Fin 3 → F} {u : Fin 3 → Fˣ}
    (herm : ∀ g, SelfAdjoint u (p g)) (idp : ∀ g, p g * p g = p g)
    (diag : ∀ g i, p g i i = d g i • (1 : O)) (tr : ∀ g, d g 0 + d g 1 + d g 2 = 1)
    (off : ∀ g, f (ρ g) = (e.ι (p g 1 0),e.ι (p g 0 2)))
    (first : ∀ g, δ (ρ g) = σ (d g 0)) :
    ∃ Z : Set B, IsOpen Z ∧ (1 : B) ∈ closure Z ∧ ∀ g, ρ g ∈ Z →
      ∃ P : Subplane C σ, ∀ i j, p g i j ∈ LinearMap.range P.toPair.map := by
  obtain ⟨Z,oz,acc,ok⟩ := D.open_conditions cr cn ct openAt cd nd h
  refine ⟨Z,oz,acc,?_⟩
  intro g hg
  obtain ⟨n,div⟩ := ok (ρ g) hg
  rw [first] at n
  rw [off] at div
  obtain ⟨a,b,r⟩ := e.parameters div
  have ne : d g 0 ≠ 0 := fun z => n (by rw [z,map_zero])
  exact ⟨⟨C.generators _ _ a,a,b,r⟩,(C.point (herm g) (idp g) (diag g) (tr g) ne a b).2⟩

end
end ACSP.Cayley.Composition
