import ACSP.WeylAddition

/-! # The Steinberg identity for the measurable symplectic symbol -/
namespace ACSP.Sp
open Matrix Kernel Kernel.CircleExtension
open scoped Matrix commutatorElement
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

namespace RankOne
open Kernel.Relations
variable [CharZero K] (i : I)
local notation "H" => GroupSp I K

variable [MeasurableSpace (GroupSp I K)] (c : localCocycles (GroupSp I K))
local notation "M" => CircleExtension c

theorem weyl_steinberg (a b d : Kˣ) (hd : d.val = 1 - a.val) :
    W i c b * (W i c (a*b))⁻¹ = W i c (d*b) * (W i c (a*(d*b)))⁻¹ := by
  have e : b.val + (-(a*b)).val = (d*b).val := by
    rw [Units.val_neg,Units.val_mul,Units.val_mul,hd]
    ring
  have f : (d*b)*(-(a*b))/b = -(a*(d*b)) := by
    rw [mul_neg,← mul_assoc,neg_div,mul_div_cancel_right,mul_comm a]
  rw [← w_inv,weyl_add i c b (-(a*b)) (d*b) e,f,w_inv]

theorem torus_ratio (a b : Kˣ) :
    T i c a * (T i c b)⁻¹ = W i c a * (W i c b)⁻¹ := by
  rw [t_eq,t_eq]
  group

theorem symbol_steinberg (z : BorelKernel (1 : Unit →* H)) (a b d : Kˣ)
    (hd : d.val = 1 - a.val) :
    symbol i z a b = symbol i z a (d*b) := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective (borelBoundaries (1 : Unit →* H)) z
  rw [symbol_word,symbol_word,mul_assoc,mul_assoc (T i u a) (T i u (d*b)),
    torus_ratio,torus_ratio,weyl_steinberg i u a b d hd]

theorem symbol_one_sub (z : BorelKernel (1 : Unit →* H)) (a d : Kˣ)
    (hd : d.val = 1 - a.val) : symbol i z a d = 0 := by
  have e := symbol_steinberg i z a 1 d hd
  rw [mul_one,(symbol_normalized i z a).2] at e
  exact e.symm

end RankOne

end
end ACSP.Sp

