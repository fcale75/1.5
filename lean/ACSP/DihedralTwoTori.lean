import ACSP.DihedralTwoBases

/-! # Integral tori intertwined by the isogeny, and their action modulo p -/
namespace ACSP.Arithmetic.Dihedral.RankOne
open Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℤ_[p]
local notation "vec" => (Fin 2 → ZMod p)
local notation "red" => (RingHom.mapMatrix (m := Fin 2) (PadicInt.toZMod (p := p)))

def adapted (s : Group₂ ℤ_[p]) (a : ℤ_[p]ˣ) := s * torus a * s⁻¹

theorem cancel (s : Group₂ ℤ_[p]) : s.val * (s⁻¹).val = 1 := by
  rw [← SpecialLinearGroup.coe_mul,mul_inv_cancel,SpecialLinearGroup.coe_one]

theorem cancel_left (s : Group₂ ℤ_[p]) : (s⁻¹).val * s.val = 1 := by
  rw [← SpecialLinearGroup.coe_mul,inv_mul_cancel,SpecialLinearGroup.coe_one]

theorem adapted_mul (s : Group₂ ℤ_[p]) (a : ℤ_[p]ˣ) :
    (adapted s a).val * s.val = s.val * (torus a).val := by
  rw [adapted,← SpecialLinearGroup.coe_mul,inv_mul_cancel_right,SpecialLinearGroup.coe_mul]

namespace TwoBases
variable {b : Matrix (Fin 2) (Fin 2) ℤ_[p]} (d : TwoBases b)

theorem intertwine (a : ℤ_[p]ˣ) :
    b * (adapted d.source a).val = (adapted d.target a).val * b := by
  have h : elementary p * (torus a).val = (torus a).val * elementary p := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [elementary,torus,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]
  have eq : (b * (adapted d.source a).val) * d.source.val =
      (adapted d.target a).val * b * d.source.val := by
    rw [Matrix.mul_assoc,adapted_mul,← Matrix.mul_assoc,d.change,Matrix.mul_assoc,h,
      Matrix.mul_assoc (adapted d.target a).val,d.change,← Matrix.mul_assoc (adapted d.target a).val,
      adapted_mul,Matrix.mul_assoc]
  simpa only [Matrix.mul_assoc,cancel,Matrix.mul_one] using
    congrArg (fun M : Mat => M * (d.source⁻¹).val) eq

def point (x y : ZMod p) : vec := (red) d.source.val *ᵥ ![x,y]

theorem point_eq (x y u v : ZMod p) : d.point x y = d.point u v ↔ x = u ∧ y = v := by
  constructor
  · intro h
    have e := congrArg (fun z : vec => (red) (d.source⁻¹).val *ᵥ z) h
    simp only [point,mulVec_mulVec,← map_mul,cancel_left,map_one,one_mulVec] at e
    exact ⟨congrFun e 0,congrFun e 1⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem point_surj (v : vec) : ∃ x y, v = d.point x y := by
  let w := (red) (d.source⁻¹).val *ᵥ v
  have h : ![w 0,w 1] = w := by funext i; fin_cases i <;> rfl
  refine ⟨w 0,w 1,?_⟩
  rw [point,h]
  unfold w
  rw [mulVec_mulVec,← map_mul,cancel,map_one,one_mulVec]

theorem point_split (x y : ZMod p) : d.point x y = d.point 0 y + d.point x 0 := by
  unfold point
  rw [← mulVec_add]
  congr 1
  funext i
  fin_cases i <;> simp

theorem killed (y : ZMod p) : (red) b *ᵥ d.point 0 y = 0 := by
  rw [point,mulVec_mulVec,← map_mul,d.change,map_mul,← mulVec_mulVec]
  have z : (red) (elementary p) *ᵥ ![0,y] = 0 := by
    funext i
    fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_two,
      RingHom.mapMatrix_apply,elementary]
  rw [z,mulVec_zero]

theorem scale_point (a : ℤ_[p]ˣ) (x : ZMod p) :
    (red) (adapted d.source a).val *ᵥ d.point x 0 =
      d.point ((reduceUnit a).val * x) 0 := by
  rw [point,mulVec_mulVec,← map_mul,adapted_mul,map_mul,← mulVec_mulVec,point]
  congr 1
  funext i
  fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_two,torus,
    RingHom.mapMatrix_apply,reduceUnit]

end TwoBases
end
end ACSP.Arithmetic.Dihedral.RankOne
