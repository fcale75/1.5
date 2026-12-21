import ACSP.CurveOddTorsion
import ACSP.HamiltonTateQuotient

/-! # Odd torsion on a quotient of a power of the cubic -/
namespace ACSP.Arithmetic.HamiltonSplit
open Inversion HamiltonCurve Module
open scoped Classical
noncomputable section


section
variable {A B D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]

theorem composite_size (f : A →+ B) (onto : Function.Surjective f) (g : B →+ D) :
    Nat.card (g.comp f).ker = Nat.card f.ker * Nat.card g.ker := by
  choose r hr using onto
  let e : (g.comp f).ker ≃ f.ker × g.ker :=
    { toFun := fun x =>
        (⟨x.val - r (f x.val),by rw [AddMonoidHom.mem_ker,map_sub,hr,sub_self]⟩,
          ⟨f x.val,x.property⟩)
      invFun := fun y => ⟨y.1.val + r y.2.val,by
        rw [AddMonoidHom.mem_ker,AddMonoidHom.comp_apply,map_add,
          AddMonoidHom.mem_ker.mp y.1.property,hr,zero_add]
        exact y.2.property⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel _ _)
      right_inv := by
        rintro ⟨x,y⟩
        have eq : f (x.val + r y.val) = y.val := by
          rw [map_add,AddMonoidHom.mem_ker.mp x.property,hr,zero_add]
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext eq)
        change x.val + r y.val - r (f (x.val + r y.val)) = x.val
        rw [eq,add_sub_cancel_right] }
  rw [Nat.card_congr e,Nat.card_prod]

theorem quotient_torsion (f : A →+ B) (onto : Function.Surjective f) [Finite f.ker]
    (m : ℕ) (divide : Function.Surjective (fun x : A => m • x)) :
    Nat.card {y : B // m • y = 0} = Nat.card {x : A // m • x = 0} := by
  let u := m • AddMonoidHom.id A
  let v := m • AddMonoidHom.id B
  have eq : v.comp f = f.comp u := AddMonoidHom.ext fun x => (map_nsmul f m x).symm
  change Nat.card v.ker = Nat.card u.ker
  apply Nat.eq_of_mul_eq_mul_left (show 0 < Nat.card f.ker from Nat.card_pos)
  rw [← composite_size f onto,eq,composite_size u divide, mul_comm]
end

namespace TateQuotient
variable {F I J k X : Type} [Field F] [NumberField F] [Field k] [CharP k 2] [IsAlgClosed k]
    [Fintype I] [Fintype J] [AddCommGroup X] {B : TatePower F I k J} (q : TateQuotient B X)

include q in
theorem torsion_size {m : ℕ} (odd : Odd m) :
    Nat.card {x : X // m • x = 0} = m ^ (2 * Fintype.card J) := by
  have : Finite q.φ.ker := by rw [q.ker]; exact B.finite_subgroup.to_subtype
  have div : Function.Surjective (fun x : J → Points k => m • x) :=
    Function.Surjective.piMap (f := fun _ : J => fun a : Points k => m • a)
      (fun _ => divide_odd odd)
  let e : {x : J → Points k // m • x = 0} ≃ (J → {a : Points k // m • a = 0}) :=
    (Equiv.subtypeEquivRight fun _ => funext_iff).trans
      (Equiv.subtypePiEquivPi (p := fun (_ : J) (a : Points k) => m • a = 0))
  rw [quotient_torsion q.φ q.onto m div,Nat.card_congr e,Nat.card_fun,torsion_card k odd,
    Nat.card_eq_fintype_card,pow_mul]

end TateQuotient

end
end ACSP.Arithmetic.HamiltonSplit
