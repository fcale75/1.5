import ACSP.HorospherePath

/-! # Rotating the quaternionic value of a pairing -/
namespace ACSP.Arithmetic.RealIsometries
noncomputable section
open Hermitian Hermitian.QuaternionModel LocalIsometry Module Topology Set
variable {D : Type} [NormedRing D] [StarRing D] [NormedAlgebra ℝ D]
    {I : Type} [Fintype I] (B : QuaternionModel ℝ D) (d : I → ℝˣ)
local notation "V" => (I → D)
local notation "H" => B.hermitian d
local notation "G" => LocalIsometry B d
local notation "basis" => Pi.basisFun D I
local notation "j" => algebraMap ℝ D

theorem norm_star (a : D) : norm B (star a) = norm B a := by
  unfold norm
  rw [star_star,← (B.comm a).eq]

theorem norm_one : norm B 1 = 1 := by
  have : Nontrivial D := B.equiv.symm.injective.nontrivial
  apply (j).injective
  rw [norm_scalar,star_one,mul_one,map_one]

theorem unit_of_norm (a : D) (p : 0 < norm B a) : IsUnit a := by
  have h : IsUnit (a * star a) := by
    rw [← norm_scalar]
    exact IsUnit.map _ (isUnit_iff_ne_zero.mpr p.ne')
  exact ((B.comm a).isUnit_mul_iff.mp h).1

theorem rotate (a b : D) (p : 0 < norm B a) (e : norm B b = norm B a) :
    ∃ c : D, norm B c = 1 ∧ b * star c = a := by
  let c := Ring.inverse b * a
  have h : b * c = a := by
    unfold c
    rw [← mul_assoc,Ring.mul_inverse_cancel _ (unit_of_norm B b (e.symm ▸ p)),one_mul]
  refine ⟨star c,?_,by rw [star_star,h]⟩
  rw [norm_star]
  apply mul_left_cancel₀ p.ne'
  rw [mul_one,← e,← IntegralRows.norm_product,h,e]

variable [FiniteDimensional ℝ D] [ContinuousStar D]
theorem join_level (ha : B.a < 0) (hb : B.b < 0)
    (x : V) (xx : (H).h x x = 0) (b r : ℝ) (pr : 0 < r)
    {y z : V} (hy : (H).h y y = j b) (hz : (H).h z z = j b)
    (ay : norm B ((H).h x y) = r) (az : norm B ((H).h x z) = r) :
    JoinedIn {p : V | norm B ((H).h x p) = r ∧ (H).h p p = j b} y z := by
  have p : 0 < norm B ((H).h x y) := ay.symm ▸ pr
  obtain ⟨c,hc,eq⟩ := rotate B _ _ p (az.trans ay.symm)
  have h (t : D) (ht : norm B t = 1) : (H).h (t • z) (t • z) = j b := by
    rw [Form.mul,Form.mul_right,hz,← mul_assoc,← Algebra.commutes,mul_assoc,
      ← norm_scalar,ht,map_one,mul_one]
  have a := join_fixed B d x xx _ (unit_of_norm B _ p) b hy (h c hc) rfl
    (by rw [Form.mul_right,eq])
  refine JoinedIn.trans (a.mono (fun w hw => ⟨(congrArg (norm B) hw.1).trans ay,hw.2⟩)) ?_
  let U := (normForm B ha hb).level
  have : SimplyConnectedSpace U := units_simply B ha hb
  let l : U → V := fun t => t.val • z
  have ct : Continuous l := continuous_subtype_val.smul continuous_const
  let u : U := ⟨c,hc⟩
  let v : U := ⟨1,norm_one B⟩
  have path := (joinedIn_univ.mpr (PathConnectedSpace.joined u v)).map ct.continuousOn
  have endpt : l v = z := one_smul D z
  rw [endpt] at path
  refine path.mono ?_
  rintro _ ⟨t,_,rfl⟩
  refine ⟨?_,h _ t.property⟩
  have ht : norm B t.val = 1 := t.property
  unfold l
  rw [Form.mul_right,IntegralRows.norm_product,norm_star,ht,mul_one,az]

end
end ACSP.Arithmetic.RealIsometries
