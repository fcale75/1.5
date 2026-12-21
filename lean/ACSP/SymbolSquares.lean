import ACSP.SteinbergSymbol

/-! # The value on a square is a commutator -/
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

theorem torus_w (a b : Kˣ) :
    T i c a * W i c b * (T i c a)⁻¹ = W i c (a^2*b) := by
  rw [t_eq,conj_product,weyl_w,weyl_w]
  simp

theorem torus_conjugate (a b : Kˣ) :
    T i c a * T i c b * (T i c a)⁻¹ = T i c (b*a^2) * (T i c (a^2))⁻¹ := by
  rw [t_eq i c b,← conj_mul,torus_w,torus_w,torus_ratio,mul_comm b,mul_neg,mul_one,w_inv]

theorem square_commutator (a b : Kˣ) :
    T i c b * T i c (a^2) * (T i c (b*a^2))⁻¹ * (T i c a * T i c b) =
      T i c b * T i c a := by
  have h := torus_conjugate i c a b
  calc
    _ = T i c b * (T i c (b*a^2) * (T i c (a^2))⁻¹)⁻¹ * (T i c a * T i c b) := by
      rw [_root_.mul_inv_rev,inv_inv,mul_assoc (T i c b) (T i c (a^2))]
    _ = _ := by rw [← h]; group

theorem symbol_square (z : BorelKernel (1 : Unit →* H)) (a b : Kˣ) :
    symbol i z b (a^2) = symbol i z b a - symbol i z a b := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective (borelBoundaries (1 : Unit →* H)) z
  have h := congrArg CircleExtension.coord (square_commutator i u a b)
  have e : (T i u b * T i u (a^2) * (T i u (b*a^2))⁻¹).base = 1 := by
    change proj (T i u b * T i u (a^2) * (T i u (b*a^2))⁻¹) = 1
    rw [map_mul,map_mul,map_inv,proj_t,proj_t,proj_t,h_mul,mul_inv_cancel]
  rw [coord_mul,e,u.property.2.1,sub_zero,coord_mul (T i u a) (T i u b),coord_mul (T i u b) (T i u a),torus_base,torus_base] at h
  rw [symbol_word,symbol_coord,symbol_coord,mul_comm b a,eq_sub_of_add_eq h]
  abel

end RankOne

end
end ACSP.Sp

