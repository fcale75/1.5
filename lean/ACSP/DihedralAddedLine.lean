import ACSP.RationalIsometry
import ACSP.DefiniteNorm

/-! # The auxiliary Hermitian form with one extra line of length one -/
namespace ACSP.Hermitian.Form
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module D V]
    (H : Form D V)

def addedLine : Form D (V × D) where
  h x y := H.h x.1 y.1 + x.2 * star y.2
  add x y z := by
    simp only [Prod.fst_add,Prod.snd_add,H.add,add_mul]
    abel
  mul a x y := by
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,H.mul,mul_add,mul_assoc]
  symm x y := by rw [star_add,star_mul,star_star,← H.symm]

def addIdentity : H.group →* H.addedLine.group where
  toFun g := ⟨g.val.prodCongr (LinearEquiv.refl D D),by
    intro x y
    exact congrArg (fun t => t + x.2 * star y.2) (g.property x.1 y.1)⟩
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    rfl
  map_mul' _ _ := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    rfl

theorem addIdentity_apply (g : H.group) (x : V × D) :
    (H.addIdentity g).val x = (g.val x.1,x.2) := rfl

theorem addIdentity_injective : Function.Injective H.addIdentity := by
  intro g h e
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  exact congrArg (fun t : H.addedLine.group => (t.val (x,0)).1) e

structure UnitPair where
  first : V
  second : V
  distinct : first ≠ second
  left : H.h first first = 1
  right : H.h second second = 1
  mixed : H.h first second = 1

end
end ACSP.Hermitian.Form
