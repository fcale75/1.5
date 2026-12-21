import ACSP.PadicSquareParity
import ACSP.SymbolParity
import ACSP.MeasurableTorus

/-! # Every symplectic symbol over the odd rational local field is bimultiplicative -/
namespace ACSP.Sp.RankOne
open Picard Picard.Sim IsLocalRing Kernel
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem padic_pair (hp : p ≠ 2) :
    ∃ u v : ℤ_[p]ˣ, ¬IsSquare (PadicInt.toZMod u.val) ∧
      ¬IsSquare (PadicInt.toZMod v.val) ∧ (units p v).val = 1 - (units p u).val := by
  obtain ⟨a,ha,hb⟩ := nonsquare_pair hp
  let x := (a.val : ℤ_[p])
  have e : PadicInt.toZMod x = a := by rw [show x = (a.val : ℤ_[p]) from rfl,map_natCast,ZMod.natCast_zmod_val]
  have f : PadicInt.toZMod (1-x) = 1-a := by rw [map_sub,map_one,e]
  have u := residue_unit x (by rw [e]; exact fun t => ha (t ▸ IsSquare.zero))
  have v := residue_unit (1-x) (by rw [f]; exact fun t => hb (t ▸ IsSquare.zero))
  refine ⟨u.unit,v.unit,?_,?_,?_⟩
  · rwa [u.unit_spec,e]
  · rwa [v.unit_spec,f]
  change ((v.unit.val : ℤ_[p]) : ℚ_[p]) = 1 - ((u.unit.val : ℤ_[p]) : ℚ_[p])
  rw [v.unit_spec,u.unit_spec,PadicInt.coe_sub,PadicInt.coe_one]

variable {I : Type} [Fintype I] [DecidableEq I] (i : I)
    [MeasurableSpace (GroupSp I ℚ_[p])] (z : BorelKernel (1 : Unit →* GroupSp I ℚ_[p]))
local notation "S" => symbol i z
local notation "D" => defect i z

theorem unit_defect (hp : p ≠ 2) (a b : ℤ_[p]ˣ) (c : ℚ_[p]ˣ) :
    D (units p a) (units p b) c = 0 := by
  obtain ⟨u,v,hu,hv,add⟩ := padic_pair hp
  rcases unit_alternative hp u hu a with s|s
  · obtain ⟨x,e⟩ := (isSquare_iff_exists_sq _).mp s
    rw [e,defect_cycle,defect_flip,defect_square]
  rcases unit_alternative hp v hv b with t|t
  · obtain ⟨y,e⟩ := (isSquare_iff_exists_sq _).mp t
    rw [e,defect_flip,defect_square]
  obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp s
  obtain ⟨y,hy⟩ := (isSquare_iff_exists_sq _).mp t
  rw [div_eq_iff_eq_mul.mp hx,div_eq_iff_eq_mul.mp hy,defect_sq_first,defect_sq_mul]
  exact defect_one_sub i z _ _ add c

theorem padic_defect (hp : p ≠ 2) (a b c : ℚ_[p]ˣ) : D a b c = 0 := by
  apply defect_vanish i z evenOrder ratio_even _ a b c
  rintro x y ⟨t,u,rfl⟩ ⟨s,v,rfl⟩ d
  rw [defect_sq_first,defect_sq_mul]
  exact unit_defect i z hp u v d

theorem symbol_mul_right (hp : p ≠ 2) (a b c : ℚ_[p]ˣ) :
    S a (b*c) = S a b + S a c :=
  (sub_eq_zero.mp (padic_defect i z hp a b c)).symm

theorem symbol_mul_left (hp : p ≠ 2) (a b c : ℚ_[p]ˣ) :
    S (a*b) c = S a c + S b c := by
  have h := padic_defect i z hp a b c
  rw [defect_left] at h
  exact (sub_eq_zero.mp h).symm

theorem symbol_skew (hp : p ≠ 2) (a b : ℚ_[p]ˣ) : S a b = -S b a := by
  have h := symbol_square i z a b
  rw [pow_two,symbol_mul_right i z hp,sub_eq_add_neg] at h
  exact neg_eq_iff_eq_neg.mp (add_left_cancel h).symm

end
end ACSP.Sp.RankOne

