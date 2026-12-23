import ACSP.CommonTorus

/-! # Two integral bases for the auxiliary isogeny

In the split order β has trace 2 and determinant p. A diagonal
entry is a unit. Clearing the upper right entry gives bases of
determinant one in which β has elementary divisors 1,p.
-/
namespace ACSP.Arithmetic.Dihedral.RankOne
open Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℤ_[p]

def elementary (p : ℕ) [Fact p.Prime] : Matrix (Fin 2) (Fin 2) ℤ_[p] :=
  !![1,0;0,(p : ℤ_[p])]

structure TwoBases (b : Mat) where
  source : Group₂ ℤ_[p]
  target : Group₂ ℤ_[p]
  change : b * source.val = target.val * elementary p

theorem pivot (b : Mat) (d : b.det = (p : ℤ_[p])) (u : IsUnit (b 0 0)) :
    Nonempty (TwoBases b) := by
  let a := u.unit
  have h : b 0 0 * (a⁻¹).val = 1 := a.val_inv
  let y : Group₂ ℤ_[p] := ⟨!![b 0 0,0;b 1 0,a.inv],by simp [det_fin_two]; rfl⟩
  refine ⟨⟨upper (-(a.inv * b 0 1)),y,?_⟩⟩
  rw [det_fin_two] at d
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper,y,elementary,Matrix.mul_apply,Fin.sum_univ_two]
  · rw [← mul_assoc,h,one_mul,neg_add_cancel]
  · rw [← d]
    linear_combination -(b 1 1) * h

theorem two_bases (large : 3 < p) (b : Mat) (d : b.det = (p : ℤ_[p]))
    (t : b 0 0 + b 1 1 = 2) : Nonempty (TwoBases b) := by
  by_cases h : PadicInt.toZMod (b 0 0) ≠ 0
  · exact pivot b d (Picard.residue_unit _ h)
  have u : IsUnit (b 1 1) := by
    apply Picard.residue_unit
    intro e
    have g := congrArg PadicInt.toZMod t
    rw [map_add,not_ne_iff.mp h,e,zero_add,map_ofNat] at g
    exact large.not_ge (le_trans
      (Nat.le_of_dvd (by decide : 0 < 2) ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp
        (by simpa using g.symm))) (by decide))
  let s := exchange ℤ_[p]
  let c := s.val * b * s.val
  have cd : c.det = (p : ℤ_[p]) := by
    unfold c
    rw [det_mul,det_mul,s.property,d,one_mul,mul_one]
  have h₀ : c 0 0 = -b 1 1 := by
    simp only [c,Matrix.mul_apply,Fin.sum_univ_two]
    simp [s,exchange]
  obtain ⟨w⟩ := pivot c cd (h₀.symm ▸ u.neg)
  refine ⟨⟨s*w.source,s⁻¹*w.target,?_⟩⟩
  have e : (s⁻¹).val * s.val = 1 := by
    rw [← SpecialLinearGroup.coe_mul,inv_mul_cancel,SpecialLinearGroup.coe_one]
  have k := congrArg (fun z : Mat => (s⁻¹).val * z) w.change
  simp only [c,← Matrix.mul_assoc,e,Matrix.one_mul] at k
  simp only [SpecialLinearGroup.coe_mul,← Matrix.mul_assoc]
  exact k

end
end ACSP.Arithmetic.Dihedral.RankOne
