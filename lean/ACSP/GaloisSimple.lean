import ACSP.GeometricGalois

/-! # Rational simplicity tested on geometric points of the adjoint group -/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel QuadraticAlgebra
open scoped Matrix MatrixGroups
noncomputable section
variable {F K : Type} [Field F] [NumberField F] [Field K] [CharZero K]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
local notation "I" => F →ₐ[ℚ] K
local notation "T" => (QuadraticAlgebra F a 0) →ₐ[ℚ] K
local notation "L" => GL (Fin 3) K
local notation "P" => ProjGenLinGroup (Fin 3) K
variable (d : Fin 3 → Fˣ)
local notation "G" => (points a d K : Type)
local notation "Q" => (G) ⧸ Subgroup.center (G)
local notation "π" => QuotientGroup.mk' (Subgroup.center (G))

/-- Stability under Galois conjugacy, expressed using representatives. -/
def invariant (N : Subgroup (Q)) : Prop :=
  ∀ (γ : Gal(K/ℚ)) (x : G), π x ∈ N → π (transport d γ x) ∈ N

/-- The geometric adjoint group is nontrivial and perfect. There are
no proper nontrivial Galois-stable normal subgroups, even abstract ones. -/
def SimpleOver (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (d : Fin 3 → Fˣ) (K : Type)
    [Field K] [CharZero K] : Prop :=
  let A := (points a d K) ⧸ Subgroup.center (points a d K)
  Nontrivial A ∧ Group.IsPerfect A ∧
    ∀ N : Subgroup A, N.Normal → invariant d N → N = ⊥ ∨ N = ⊤

variable [IsAlgClosed K] [Normal ℚ K]

omit [IsAlgClosed K] in
theorem all_factors (s : (I) → (T)) (hs : Section s) (N : Subgroup (Q))
    (inv : invariant d N) (ne : N ≠ ⊥) (i : I) :
    ∃ x ∈ N.map (factors d s hs).toMonoidHom, x i ≠ 1 := by
  rw [Ne,Subgroup.eq_bot_iff_forall] at ne
  push Not at ne
  obtain ⟨u,hu,nu⟩ := ne
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (G)) u
  have nc : x ∉ Subgroup.center (G) := fun e => nu (MonoidHom.mem_ker.mp (by rwa [QuotientGroup.ker_mk']))
  rw [center_iff d s hs] at nc
  push Not at nc
  obtain ⟨j,hj⟩ := nc
  obtain ⟨γ,eq⟩ := transitive (s j) (s i)
  refine ⟨_,⟨_,inv γ x hu,rfl⟩,?_⟩
  change factors d s hs (π (transport d γ x)) i ≠ 1
  rw [factors_value,← eq,Ne,ProjGenLinGroup.mk_eq_one]
  exact transport_noncentral d γ x hj

theorem simple_over : SimpleOver a d K := by
  obtain ⟨s,hs⟩ := exists_section (F := F) (a := a) (K := K)
  let e := factors d s hs
  have : IsSimpleGroup (P) := SplitSL.simple_pgl
  have : Group.IsPerfect (P) := SplitSL.perfect_pgl
  have : Nonempty (I) := ⟨IsAlgClosed.lift⟩
  have : Finite (I) := inferInstance
  have : Group.IsPerfect ((I) → (P)) := SplitSL.perfect_product
  refine ⟨e.symm.injective.nontrivial,?_,?_⟩
  · exact Group.IsPerfect.ofSurjective (f := e.symm.toMonoidHom) e.symm.surjective
  intro N norm h
  by_cases ne : N = ⊥
  · exact .inl ne
  right
  apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
  rw [Subgroup.map_top_of_surjective e.toMonoidHom e.surjective]
  exact SplitSL.normal_product _ (norm.map e.toMonoidHom e.surjective) (all_factors d s hs N h ne)

end
end ACSP.Picard.Sim.Geometric
