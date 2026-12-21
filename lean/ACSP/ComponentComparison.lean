import ACSP.ChangeArithmeticLevel
import ACSP.ComponentStages

/-!
# Comparison with the discrete cohomology of a component

A class with trivial coefficients in positive characteristic is a
homomorphism of finite image when the lattice is finitely generated.
It therefore extends to the profinite completion, for every compact
open level and independently of the initial choice of level.
-/
namespace ACSP.Arithmetic
open Topology Levels Kernel
noncomputable section
variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G] (ρ : R →* G)
    (U W : OpenSubgroup G) (cp : IsCompact (U : Set G)) (cw : IsCompact (W : Set G))
    (dense : DenseRange ρ)

variable (k : Type) [Field k]

abbrev degreeOne := HOne (MonoidHom.id R) ρ k (OrderDual.toDual W)

def evaluateClass : degreeOne ρ W k ≃ₗ[k] (Additive (lattice ρ W) →+ k) :=
  homs (MonoidHom.id R) ρ k (OrderDual.toDual W)

omit [T2Space G] [TotallyDisconnectedSpace G] in
theorem evaluate_onComponent (f : V (pre (p ρ U) W) k) :
    evaluateClass ρ W k (onComponent (j ρ U) (p ρ U) W f) =
      discrete (j ρ U) (pre (p ρ U) W) k f := by
  exact (homs (j ρ U) (p ρ U) k (OrderDual.toDual W)).apply_symm_apply _

include cp cw dense in
theorem bijective_component [Group.FG (lattice ρ W)] (ℓ : ℕ) [CharP k ℓ] (pos : 0 < ℓ) :
    Function.Bijective (onComponent (k := k) (j ρ U) (p ρ U) W) := by
  constructor
  · intro x y h
    apply discrete_injective (rational_dense ρ (cosetAction ρ U))
      (W.isOpen.preimage (projection_continuous _ _))
    rw [← evaluate_onComponent,← evaluate_onComponent,h]
  intro x
  let f : lattice ρ W →* Multiplicative k :=
    AddMonoidHom.toMultiplicativeRight (evaluateClass ρ W k x)
  have : Finite f.range := finite_values ℓ pos f
  let _ : TopologicalSpace f.range := ⊥
  have : DiscreteTopology f.range := ⟨rfl⟩
  obtain ⟨g,cg,hg⟩ := complete_at ρ U W cp cw dense
  let a := (hatMap f.rangeRestrict).comp g
  have ca : Continuous a := (hatMap_continuous _).comp cg
  let z : V (pre (p ρ U) W) k := ⟨fun y => (a y).val.toAdd,fun y w => by
    simp only [map_mul,Subgroup.coe_mul,toAdd_mul],
    (IsLocallyConstant.of_discrete (fun y : f.range => y.val.toAdd)).comp_continuous ca⟩
  refine ⟨z,?_⟩
  apply (evaluateClass ρ W k).injective
  rw [evaluate_onComponent]
  apply AddMonoidHom.ext
  intro y
  change (hatMap f.rangeRestrict (g (atLevel (j ρ U) (pre (p ρ U) W) y.toMul))).val.toAdd =
    (f y.toMul).toAdd
  exact congrArg (fun b : f.range => b.val.toAdd) ((congrArg (hatMap f.rangeRestrict)
    (hg y.toMul)).trans (hatMap_apply f.rangeRestrict y.toMul))

def componentEquiv [Group.FG (lattice ρ W)] (ℓ : ℕ) [CharP k ℓ] (pos : 0 < ℓ) :
    V (pre (p ρ U) W) k ≃ₗ[k] degreeOne ρ W k :=
  LinearEquiv.ofBijective _ (bijective_component ρ U W cp cw dense k ℓ pos)

end
end ACSP.Arithmetic
