import ACSP.ReversalPair

/-!
# Extending two prescribed images

Correct the first vector and then the second, leaving the common
orthogonal complement fixed. Equality of two linear maps can be
tested on the two lines and this complement separately.
-/
namespace ACSP.Hermitian.Reversal
open QuaternionModel
noncomputable section
variable {F D V : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    [AddCommGroup V] [Module D V] {H : Form D V} (B : QuaternionModel F D)
    {e f : V} {u : D} {k l : F} (X : Coefficients u k)
local notation "ι" => algebraMap F D

structure Turn (H : Form D V) (e : V) (u : D) (g : H.group) : Prop where
  axis : g.val e = u • e
  away : ∀ x, H.h x e = 0 → g.val x = x

theorem reverse_zero (ef : H.h e f = 0) : H.h f e = 0 := by rw [H.symm,ef,star_zero]

theorem test {g r : H.group} (he : H.h e e ≠ 0) (hf : H.h f f ≠ 0)
    (ef : H.h e f = 0) (a : g.val e = r.val e) (b : g.val f = r.val f)
    (away : ∀ x, H.h x e = 0 → H.h x f = 0 → g.val x = r.val x) : g = r := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  let y := x - (H.h x e * (H.h e e)⁻¹) • e
  have ye : H.h y e = 0 := by
    unfold y
    rw [H.sub_left,H.mul,mul_assoc,inv_mul_cancel₀ he,mul_one,sub_self]
  let z := y - (H.h y f * (H.h f f)⁻¹) • f
  have ze : H.h z e = 0 := by
    unfold z
    rw [H.sub_left,H.mul,reverse_zero ef,ye,mul_zero,sub_zero]
  have zf : H.h z f = 0 := by
    unfold z
    rw [H.sub_left,H.mul,mul_assoc,inv_mul_cancel₀ hf,mul_one,sub_self]
  have eq := away z ze zf
  simpa only [z,y,map_sub,map_smul,a,b,sub_left_inj] using eq

variable [CharZero D]

include B in
theorem carry {y : V} (ne : l ≠ 0) (he : H.h e e = ι l) (hy : H.h y y = ι l) :
    ∃ g : H.group, g.val e = y ∧ ∀ x, H.h x e = 0 → H.h x y = 0 → g.val x = x := by
  have all : HasSteps (⊤ : Subgroup H.group) := fun _ _ _ _ => Subgroup.mem_top _
  obtain ⟨g,_,a,b⟩ := HasSteps.carry B all (d := Units.mk0 l ne) he hy
  exact ⟨g,a,b⟩

include B in
theorem turn_exists (ne : l ≠ 0) (he : H.h e e = ι l) (one : u * star u = 1) :
    ∃ g, Turn H e u g := by
  have h : H.h (u • e) (u • e) = ι l := by
    rw [H.mul,H.mul_right,he,Algebra.commutes l,← mul_assoc,one,one_mul]
  obtain ⟨g,a,b⟩ := carry B ne he h
  exact ⟨g,a,fun x hx => b x hx (by rw [H.mul_right,hx,zero_mul])⟩

include B in
theorem change_pair (nk : k ≠ 0) (nl : l ≠ 0) (he : H.h e e = ι l)
    (hf : H.h f f = ι k * ι l) (ef : H.h e f = 0) :
    ∃ g : H.group, g.val e = X.left e f ∧ g.val f = X.right e f ∧
      ∀ x, H.h x e = 0 → H.h x f = 0 → g.val x = x := by
  obtain ⟨a,b,c⟩ := lengths B X he hf ef
  obtain ⟨g,ge,fixg⟩ := carry B nl he a
  have second : H.h (g.val f) (g.val f) = ι (k*l) := by rw [g.property,hf,map_mul]
  obtain ⟨r,rf,fixr⟩ := carry B (mul_ne_zero nk nl) second (b.trans (map_mul _ k l).symm)
  refine ⟨r*g,?_,rf,?_⟩
  · rw [Subgroup.coe_mul,LinearEquiv.mul_apply,ge]
    exact fixr _ (by rw [← ge,g.property,ef]) c
  intro x xe xf
  have fix : g.val x = x := fixg _ xe (by
    rw [Coefficients.left,H.add_right,H.mul_right,H.mul_right,xe,xf,zero_mul,zero_mul,zero_add])
  rw [Subgroup.coe_mul,LinearEquiv.mul_apply,fix]
  apply fixr
  · exact (congrArg (fun t => H.h t (g.val f)) fix.symm).trans ((g.property x f).trans xf)
  rw [Coefficients.right,H.add_right,H.mul_right,H.mul_right,xe,xf,zero_mul,zero_mul,zero_add]

omit [CharZero D] in
theorem both (one : u * star u = 1) {g r : H.group} (a : Turn H e u g)
    (b : Turn H f u r) (ef : H.h e f = 0) {x y : D}
    (hx : x*u = star u*x) (hy : y*u = star u*y) :
    u • (g*r).val (x • e + y • f) = x • e + y • f := by
  have re : (g*r).val e = u • e := by
    rw [Subgroup.coe_mul,LinearEquiv.mul_apply,b.away _ ef,a.axis]
  have rf : (g*r).val f = u • f := by
    rw [Subgroup.coe_mul,LinearEquiv.mul_apply,b.axis,map_smul,a.away _ (reverse_zero ef)]
  rw [map_add,map_smul,map_smul,re,rf,smul_add,← mul_smul x,← mul_smul y,hx,hy,
    ← mul_smul,← mul_smul,← mul_assoc,← mul_assoc,one,one_mul,one_mul]

include B in
theorem reverse_pair (nk : k ≠ 0) (nl : l ≠ 0) (he : H.h e e = ι l)
    (hf : H.h f f = ι k * ι l) (ef : H.h e f = 0)
    (one : u * star u = 1) {g r : H.group} (a : Turn H e u g)
    (b : Turn H f u r) (coef : Nonempty (Coefficients u k)) :
    ∃ w : H.group, (g*r)*w*(g*r) = w := by
  obtain ⟨Y⟩ := coef
  obtain ⟨w,we,wf,fix⟩ := change_pair B Y nk nl he hf ef
  refine ⟨w,test (e := e) (f := f) ?_ ?_ ef ?_ ?_ ?_⟩
  · rw [he]
    exact (map_ne_zero _).mpr nl
  · rw [hf]
    exact mul_ne_zero ((map_ne_zero _).mpr nk) ((map_ne_zero _).mpr nl)
  · change (g*r).val (w.val (g.val (r.val e))) = w.val e
    rw [b.away _ ef,a.axis,map_smul,we,map_smul]
    exact both one a b ef Y.au Y.bu
  · change (g*r).val (w.val (g.val (r.val f))) = w.val f
    rw [b.axis,map_smul,a.away _ (reverse_zero ef),map_smul,wf,map_smul]
    apply both one a b ef _ Y.du
    rw [neg_mul,mul_neg,mul_assoc,Y.cu,← mul_assoc,Algebra.commutes k,mul_assoc]
  intro x xe xf
  change g.val (r.val (w.val (g.val (r.val x)))) = w.val x
  rw [b.away x xf,a.away x xe,fix x xe xf,b.away x xf,a.away x xe]

end
end ACSP.Hermitian.Reversal
