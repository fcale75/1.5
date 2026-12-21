import ACSP.UltraExponential
import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Field.ProperSpace

/-! # An open subgroup of the units with the regular Galois action

Use the same small ball of coefficients for every element of a
normal basis. Exponentiation identifies the product of these balls
with an open subgroup of norm-one elements for the absolute value.
-/
namespace ACSP.LocalIndex
open NormedSpace Filter Topology
noncomputable section
variable {K L : Type} [NontriviallyNormedField K] [NontriviallyNormedField L]
    [NormedAlgebra K L] [CompleteSpace K] [CompleteSpace L] [FiniteDimensional K L]
    [IsGalois K L]
local notation "G" => L ≃ₐ[K] L

def normalMap (K L : Type) [NontriviallyNormedField K] [NontriviallyNormedField L]
    [NormedAlgebra K L] [CompleteSpace K] [FiniteDimensional K L] [IsGalois K L] :
    ((L ≃ₐ[K] L) → K) ≃L[K] L :=
  (IsGalois.normalBasis K L).equivFun.symm.toContinuousLinearEquiv

omit [CompleteSpace L] in
theorem normalMap_action (g : G) (x : G → K) :
    normalMap K L (fun a => x (g⁻¹*a)) = g (normalMap K L x) := by
  let b := IsGalois.normalBasis K L
  change b.equivFun.symm _ = g (b.equivFun.symm x)
  rw [Module.Basis.equivFun_symm_apply,Module.Basis.equivFun_symm_apply,map_sum]
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft g)
  intro a
  change g (x a • b a) = x (g⁻¹*(g*a)) • b (g*a)
  have e : b (g*a) = g (b a) := by
    rw [show b (g*a) = (g*a) (b 1) from IsGalois.normalBasis_apply _,
      show b a = a (b 1) from IsGalois.normalBasis_apply _]
    rfl
  rw [inv_mul_cancel_left,map_smul,e]

variable [IsUltrametricDist K] [IsUltrametricDist L] [CharZero L]

def smallBall (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    {r : ℝ} (hr : 0 < r) : AddSubgroup K where
  carrier := {x | ‖x‖ < r}
  zero_mem' := by simpa using hr
  add_mem' := fun hx hy => (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  neg_mem' := fun hx => by simpa using hx

theorem regular_units {p : ℕ} [Fact p.Prime] (small : ‖(p : L)‖ < 1) :
    ∃ (U : AddSubgroup K) (i : ((L ≃ₐ[K] L) → Multiplicative U) →* Lˣ),
      Function.Injective i ∧ IsOpen (i.range : Set Lˣ) ∧
      (∀ x, ‖(i x).val‖ = 1) ∧
      ∀ g x, i (fun a => x (g⁻¹*a)) = Units.map g.toRingEquiv.toMonoidHom (i x) := by
  obtain ⟨near,V,hV,inj,ball,unit⟩ := exponential small
  let b := normalMap K L
  have image : map b (𝓝 0) = 𝓝 0 := by rw [b.map_nhds_eq,map_zero]
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
    (show b ⁻¹' V ∈ 𝓝 0 from mem_map.mp (image.symm ▸ hV))
  let U := smallBall K hr
  let val : ((L ≃ₐ[K] L) → Multiplicative U) → (G → K) := fun x a => (x a).toAdd.val
  have mem (x) : b (val x) ∈ V := sub (by
    rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff hr]
    exact fun a => (x a).toAdd.property)
  let i : ((L ≃ₐ[K] L) → Multiplicative U) →* Lˣ :=
    { toFun := fun x => Units.mk0 (exp (b (val x))) (norm_pos_iff.mp (by
        rw [unit _ (mem x)]; exact one_pos))
      map_one' := Units.ext (show exp (b 0) = 1 by rw [map_zero,exp_zero])
      map_mul' := fun x y => Units.ext (show exp (b (val x + val y)) =
          exp (b (val x)) * exp (b (val y)) by
        rw [map_add,exp_add_of_mem_ball (ball (mem x)) (ball (mem y))]) }
  refine ⟨U,i,?_,?_,fun x => unit _ (mem x),?_⟩
  · intro x y h
    have e := b.injective (inj (mem x) (mem y) (congrArg Units.val h))
    exact funext fun a => Multiplicative.toAdd.injective (Subtype.ext (congrFun e a))
  · have openAt : ∀ᶠ z : L in 𝓝 1, ∃ x, (i x).val = z := by
      rw [← near,eventually_map,← image,eventually_map]
      filter_upwards [Metric.ball_mem_nhds (0 : G → K) hr] with u hu
      rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff hr] at hu
      exact ⟨fun a => Multiplicative.ofAdd (⟨u a,hu a⟩ : U),rfl⟩
    apply i.range.isOpen_of_mem_nhds (g := 1)
    filter_upwards [(Units.continuous_val.tendsto (1 : Lˣ)).eventually openAt] with z hz
    obtain ⟨x,hx⟩ := hz
    exact ⟨x,Units.ext hx⟩
  intro g x
  apply Units.ext
  change exp (normalMap K L (fun a => val x (g⁻¹*a))) = g (exp (normalMap K L (val x)))
  rw [normalMap_action,map_exp_of_mem_ball g g.toLinearMap.continuous_of_finiteDimensional _
    (ball (mem x))]

end
end ACSP.LocalIndex
