import ACSP.SphericalShear
import ACSP.IntegralGL

/-! # Integral conjugacy of an involution of determinant minus one -/
namespace ACSP.ClassSet.Neighbor
open Matrix SplitCoordinates Sp.Line
noncomputable section
variable {P : Type} [Field P] {O : Subring P}
local notation "G" => GL (Fin 2) P
local notation "J" => scaling P (-1)
local notation "W" => interchange P
local notation "Δ" => GeneralLinearGroup.det

theorem integral_product {a b : G} (ha : integralGL O a) (hb : integralGL O b) :
    integralGL O (a*b) :=
  integralGL.iff_units.mpr ((integralRing O).toSubmonoid.units.mul_mem
    (integralGL.iff_units.mp ha) (integralGL.iff_units.mp hb))

theorem integral_inverse {a : G} (ha : integralGL O a) : integralGL O a⁻¹ :=
  ⟨ha.2,ha.1⟩

theorem integral_lift {m : Matrix (Fin 2) (Fin 2) O} (h : IsUnit m.det) :
    ∃ g : G, integralGL O g ∧ g.val = O.subtype.mapMatrix m := by
  obtain ⟨k,rfl⟩ := (isUnit_iff_isUnit_det m).mpr h
  refine ⟨GeneralLinearGroup.map O.subtype k,⟨?_,?_⟩,rfl⟩
  · exact fun i j => (k.val i j).property
  · exact fun i j => (k.inv i j).property

theorem integral_involution [IsLocalRing O] (two : IsUnit (2 : O)) {t : G}
    (ht : integralGL O t) (sq : t*t = 1) (det : t.val.det = -1) :
    ∃ g : G, integralGL O g ∧ t*g = g*J := by
  have jsq : J*J = 1 := by rw [← map_mul,neg_mul_neg,one_mul,map_one]
  have jd : (J).val.det = -1 := by simp [scaling,dilation,Sp.Line.scale,det_fin_two]
  have ji : integralGL O J := scaling_integral (O.neg_mem O.one_mem) (O.neg_mem O.one_mem)
  have tj := integral_product ht ji
  let A : Matrix (Fin 2) (Fin 2) O := fun i j => ⟨(t*J).val i j,tj.1 i j⟩
  have e : O.subtype.mapMatrix A = t.val*(J).val := rfl
  have d : A.det = 1 := by
    apply O.subtype_injective
    rw [RingHom.map_det,e,det_mul,det,jd,map_one,neg_mul_neg,one_mul]
  have sum : (1+A).det + (1-A).det = 2*2 := by
    simp only [det_fin_two,Matrix.add_apply,Matrix.sub_apply,Matrix.one_apply] at d ⊢
    norm_num
    linear_combination 2*d
  have ts : t.val*t.val = 1 := congrArg Units.val sq
  have js : (J).val*(J).val = 1 := congrArg Units.val jsq
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add (sum.symm ▸ two.mul two :
      IsUnit ((1+A).det + (1-A).det)) with plus | minus
  · obtain ⟨g,hg,ge⟩ := integral_lift plus
    refine ⟨g,hg,Units.ext ?_⟩
    rw [Units.val_mul,Units.val_mul,ge,map_add,map_one,e,mul_add,add_mul,← mul_assoc,ts,
      mul_assoc,js,one_mul,mul_one,add_comm]
  obtain ⟨g,hg,ge⟩ := integral_lift minus
  have anti : (W).val * (J).val = -((J).val * (W).val) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [scaling,dilation,Sp.Line.scale,interchange,Matrix.mul_apply,Fin.sum_univ_two]
  have neg : t.val * g.val = -(g.val * (J).val) := by
    rw [ge,map_sub,map_one,e,mul_sub,sub_mul,← mul_assoc,ts,mul_assoc,js,one_mul,mul_one,neg_sub]
  refine ⟨g*W,integral_product hg (integral_interchange O),Units.ext ?_⟩
  simp only [Units.val_mul]
  rw [← mul_assoc,neg,mul_assoc g.val (W).val (J).val,anti,mul_neg,neg_mul,mul_assoc]

end
end ACSP.ClassSet.Neighbor
