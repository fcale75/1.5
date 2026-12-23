import ACSP.DihedralOrderedCurve
import ACSP.OrderAdjointUniqueness

/-! # Identifying a ring with the geometric endomorphisms of a group curve

In the categorical notation f ≫ g means first f and then g.
The ring product of endomorphisms is composition in the opposite order.
-/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Orders
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap
noncomputable section
set_option maxHeartbeats 2400000
variable {k : Type} [Field k] {d : AbelianInvariants k}
    {E : Over (Spec (CommRingCat.of k))} [GrpObj E] [IsCommMonObj E]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

structure CurveOrderMap (O : Type) [Ring O] (E : Over (Spec (CommRingCat.of k))) [GrpObj E] where
  endo : O → (E ⟶ E)
  [hom : ∀ b, IsMonHom (endo b)]
  add : ∀ b c, endo (b+c) = endo b * endo c
  mul : ∀ b c, endo (b*c) = endo c ≫ endo b
  one : endo 1 = 𝟙 E
  faith : Function.Injective endo
  full : ∀ f : E ⟶ E, IsMonHom f → ∃ b, endo b = f

namespace CurveOrderMap
attribute [instance] hom
variable {O : Type} [Ring O] (u : CurveOrderMap O E)

def additive : O →+ Additive (E ⟶ E) :=
  AddMonoidHom.mk' (fun b => Additive.ofMul (u.endo b)) (fun x y => congrArg _ (u.add x y))

theorem integer (n : ℤ) : u.endo (n : O) = (𝟙 E)^n := by
  have h := map_zsmul u.additive n (1 : O)
  rw [zsmul_eq_mul,_root_.mul_one] at h
  change Additive.ofMul (u.endo (n : O)) = Additive.ofMul ((u.endo 1)^n) at h
  exact Additive.ofMul.injective (by rw [u.one] at h; exact h)

@[instance_reducible]
def action : Module O (Additive (pt ⟶ E)) where
  smul b x := Additive.ofMul (x.toMul ≫ u.endo b)
  one_smul x := by change Additive.ofMul (_ ≫ _) = _; rw [u.one,Category.comp_id]; rfl
  mul_smul b c x := by
    change Additive.ofMul (x.toMul ≫ u.endo (b*c)) =
      Additive.ofMul ((x.toMul ≫ u.endo c) ≫ u.endo b)
    rw [u.mul,Category.assoc]
  smul_zero b := congrArg Additive.ofMul (one_comp (u.endo b))
  smul_add b x y := congrArg Additive.ofMul (mul_comp x.toMul y.toMul (u.endo b))
  zero_smul x := by
    change Additive.ofMul (x.toMul ≫ u.endo 0) = _
    rw [← Int.cast_zero (R := O),u.integer,zpow_zero,comp_one]
    rfl
  add_smul b c x := by
    change Additive.ofMul (x.toMul ≫ u.endo (b+c)) =
      Additive.ofMul ((x.toMul ≫ u.endo b)*(x.toMul ≫ u.endo c))
    rw [u.add,comp_mul]

variable [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
def degree (d : AbelianInvariants k) (b : O) : ℤ := d.degree (u.endo b)

omit [IsCommMonObj E] in
theorem degree_mul (law : AbelianLaws d) (b c : O) :
    u.degree d (b*c) = u.degree d b * u.degree d c := by
  unfold degree
  rw [u.mul,law.degrees.comp rfl rfl _ inferInstance _ inferInstance,Nat.cast_mul,mul_comm]

theorem degree_integer (law : AbelianLaws d) (dim : d.dim E = 1) (n : ℤ) :
    u.degree d (n : O) = n^2 := by
  unfold degree
  rw [u.integer,law.curve E dim]
end CurveOrderMap

end
end ACSP.Arithmetic.Dihedral
