import ACSP.PELDualScalars

/-! # Automorphisms reducing to the identity and their derivatives -/
namespace ACSP.Picard.Sim.PEL
noncomputable section
open scoped TensorProduct DualNumber
open TrivSqZeroExt
variable {S V : Type} [CommRing S] [Algebra ℚ S] [AddCommGroup V] [Module ℚ V]
local notation "M" => S ⊗[ℚ] V
local notation "W" => (DualNumber S) ⊗[ℚ] V

def firstOrderMap (X : Module.End S (M)) : Module.End (DualNumber S) (W) where
  toFun v := dualVector (vectorValue v) (vectorDerivative v + X (vectorValue v))
  map_add' x y := by rw [map_add,map_add,map_add,dualVector_add,add_add_add_comm]
  map_smul' r v := by
    obtain ⟨x,y,rfl⟩ := dualVector_surj v
    simp only [dualVector_scalar,dualVector_value,dualVector_derivative,map_smul,
      RingHom.id_apply,smul_add,add_assoc]

theorem firstOrderMap_apply (X : Module.End S (M)) (x y : M) :
    firstOrderMap X (dualVector x y) = dualVector x (y + X x) := by
  change dualVector _ _ = _
  rw [dualVector_value,dualVector_derivative]

theorem firstOrderMap_inverse (X : Module.End S (M)) :
    (firstOrderMap X).comp (firstOrderMap (-X)) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  obtain ⟨x,y,rfl⟩ := dualVector_surj v
  rw [LinearMap.comp_apply,firstOrderMap_apply,firstOrderMap_apply,LinearMap.neg_apply,
    add_assoc,neg_add_cancel,add_zero,LinearMap.id_apply]

def firstOrderAut (X : Module.End S (M)) : (W) ≃ₗ[DualNumber S] (W) :=
  LinearEquiv.ofLinearMap (firstOrderMap X) (firstOrderMap (-X)) (firstOrderMap_inverse X)
    (by have h := firstOrderMap_inverse (-X); rw [show - -X = X from neg_neg X] at h; exact h)

theorem firstOrderAut_apply (X : Module.End S (M)) (x y : M) :
    firstOrderAut X (dualVector x y) = dualVector x (y + X x) :=
  firstOrderMap_apply X x y

def firstOrderPart (g : (W) ≃ₗ[DualNumber S] (W)) : Module.End S (M) where
  toFun x := vectorDerivative (g (constantVector x))
  map_add' x y := by rw [map_add,map_add,map_add]
  map_smul' s x := by
    have h : constantVector (s • x) = (inl s : DualNumber S) • constantVector x := by
      rw [dualVector_scalar_const,fst_inl,snd_inl,zero_smul,dualVector_zero]
    rw [h,map_smul]
    obtain ⟨u,v,e⟩ := dualVector_surj (g (constantVector x))
    rw [e,dualVector_inl,dualVector_derivative,dualVector_derivative]
    rfl

theorem firstOrderPart_apply (g : (W) ≃ₗ[DualNumber S] (W))
    (h : ∀ v, vectorValue (g v) = vectorValue v) (x y : M) :
    g (dualVector x y) = dualVector x (y + firstOrderPart g x) := by
  have e (u : M) : g (constantVector u) = dualVector u (firstOrderPart g u) := by
    have v := dualVector_parts (g (constantVector u))
    rw [h,(constantVector_parts u).1] at v
    exact v.symm
  rw [dualVector,map_add,map_smul,e,e,dualVector_eps,dualVector_add,add_zero,add_comm]

theorem firstOrderPart_aut (X : Module.End S (M)) : firstOrderPart (firstOrderAut X) = X := by
  apply LinearMap.ext
  intro x
  change vectorDerivative (firstOrderAut X (constantVector x)) = _
  rw [← dualVector_zero,firstOrderAut_apply,dualVector_derivative,zero_add]

end
end ACSP.Picard.Sim.PEL

