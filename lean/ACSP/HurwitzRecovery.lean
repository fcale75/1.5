import ACSP.HurwitzThirteen

/-!
# Inverting the substitution on all thirteen generators

The extra relation on the vertical translation is recovered using
only the action of the two rotations and centrality in the cusp.
-/
namespace ACSP.Hurwitz.Words
noncomputable section
variable {G D : Type} [Group G] [Group D]

namespace Thirteen
variable (x : Thirteen G)

theorem rotations (h : ∀ g ∈ x.short, g = 1) :
    x.d ^ 3 = 1 ∧ x.d⁻¹ * x.c⁻¹ * x.d * x.c⁻¹ * x.d * x.c⁻¹ * x.d⁻¹ = x.i ∧
    x.d⁻¹ * x.c * x.d * x.c * x.d⁻¹ = x.r ∧ x.d * x.c⁻¹ * x.d⁻¹ * x.c = x.u :=
  rotational_identities x.i x.r x.u x.c
    (h _ (List.getElem_mem (show 0 < x.short.length from by change 0 < 68; decide)))
    (mul_inv_eq_one.mp (by rw [← inv_pow]; exact h _ (List.getElem_mem (show 1 < x.short.length from by change 1 < 68; decide))))
    (h _ (List.getElem_mem (show 2 < x.short.length from by change 2 < 68; decide)))
    (h _ (List.getElem_mem (show 4 < x.short.length from by change 4 < 68; decide)))
    (h _ (List.getElem_mem (show 5 < x.short.length from by change 5 < 68; decide)))
    (h _ (List.getElem_mem (show 6 < x.short.length from by change 6 < 68; decide)))
    ((bracket_comm _ _).mp (h _ (List.getElem_mem (show 8 < x.short.length from by change 8 < 68; decide))))
    (mul_inv_eq_one.mp (h _ (List.getElem_mem (show 9 < x.short.length from by change 9 < 68; decide))))
    (mul_inv_eq_one.mp (h _ (List.getElem_mem (show 10 < x.short.length from by change 10 < 68; decide))))

theorem vertical (h : ∀ g ∈ x.short, g = 1) (hi : x.i * x.t * x.i⁻¹ = x.ti) :
    x.i ^ 2 * x.t * x.i⁻¹ ^ 2 * x.t * (x.u * x.t * x.u⁻¹ * x.t⁻¹) = x.p := by
  have ht : Commute x.t x.p := (bracket_comm _ _).mp (h _ (List.getElem_mem (show 11 < x.short.length from by change 11 < 68; decide)))
  have hq : Commute x.t x.q := (bracket_comm _ _).mp (h _ (List.getElem_mem (show 12 < x.short.length from by change 12 < 68; decide)))
  have hk : Commute x.t x.k := (bracket_comm _ _).mp (h _ (List.getElem_mem (show 13 < x.short.length from by change 13 < 68; decide)))
  have hv : Commute x.q x.k := (bracket_comm _ _).mp (h _ (List.getElem_mem (show 28 < x.short.length from by change 28 < 68; decide)))
  have e : x.i * x.ti * x.i⁻¹ = x.t⁻¹ * x.p * x.q * x.k :=
    mul_inv_eq_one.mp (h _ (List.getElem_mem (show 40 < x.short.length from by change 40 < 68; decide)))
  have f : x.u * x.t * x.u⁻¹ = x.t * x.q⁻¹ * x.k⁻¹ :=
    mul_inv_eq_one.mp (h _ (List.getElem_mem (show 54 < x.short.length from by change 54 < 68; decide)))
  rw [show x.i ^ 2 * x.t * x.i⁻¹ ^ 2 = x.i * x.ti * x.i⁻¹ by simp only [← hi,sq,mul_assoc],e,f]
  have a := ((ht.mul_right hq).mul_right hk).inv_left.mul_inv_cancel
  rw [inv_inv] at a
  have b := (hq.inv_right.mul_right hk.inv_right).mul_inv_cancel
  rw [mul_assoc x.t⁻¹ x.p,mul_assoc x.t⁻¹ (x.p * x.q),a,
    mul_assoc x.t,b,hv.inv_left.inv_right.eq]
  group

theorem cycle (h : ∀ g ∈ x.short, g = 1) :
    x.c * x.t * x.c⁻¹ = x.t ∧ x.c * x.ti * x.c⁻¹ = x.tj ∧
    x.c * x.tj * x.c⁻¹ = x.tk :=
  ⟨mul_inv_eq_one.mp (h _ (List.getElem_mem (show 62 < x.short.length from by change 62 < 68; decide))),
   mul_inv_eq_one.mp (h _ (List.getElem_mem (show 63 < x.short.length from by change 63 < 68; decide))),
   mul_inv_eq_one.mp (h _ (List.getElem_mem (show 64 < x.short.length from by change 64 < 68; decide)))⟩

theorem recover (h : x.Valid) :
    expand x.a x.b = x ∧ x.a ^ 6 = 1 ∧ x.a ^ 4 = x.d := by
  obtain ⟨w2,wd,hb,hi,hs,hq,hk,rest⟩ := (x.decompose).mp h
  obtain ⟨d3,ri,rr,ru⟩ := x.rotations rest
  have a3 : x.a ^ 3 = x.w := by rw [a,wd.mul_pow,d3,mul_one,pow_succ,w2,one_mul]
  have a4 : x.a ^ 4 = x.d := by
    rw [pow_succ,a3,a,← mul_assoc,← sq,w2,one_mul]
  have c3 : x.b⁻¹ ^ 3 = x.c := by rw [inv_pow,hb,inv_inv]
  refine ⟨?_,by rw [show 6 = 3*2 by decide,pow_mul,a3,w2],a4⟩
  have t : x.w * x.b * x.r⁻¹ ^ 2 = x.t := by
    rw [b,← mul_assoc,← mul_assoc,← sq,w2,one_mul,inv_pow,mul_assoc,mul_inv_cancel,mul_one]
  obtain ⟨ct,cj,ck⟩ := x.cycle rest
  have turn (z : G) : x.c * z * x.c⁻¹ * x.t * (x.c * z * x.c⁻¹)⁻¹ =
      x.c * (z * x.t * z⁻¹) * x.c⁻¹ := by
    conv_lhs => rw [← ct]
    group
  have tj : x.c * x.i * x.c⁻¹ * x.t * (x.c * x.i * x.c⁻¹)⁻¹ = x.tj := by
    rw [turn,hi,cj]
  have tk := (turn (x.c * x.i * x.c⁻¹)).trans (by rw [tj,ck] : _ = x.tk)
  simp only [expand,a3,a4,c3,ri,rr,ru,t,hi,hs,tj,tk,x.vertical rest hi,hq,hk]

theorem to_pair (h : x.Valid) : ∀ g ∈ relations x.a x.b, g = 1 := by
  obtain ⟨e,six,four⟩ := x.recover h
  rw [split_pair,e,four]
  exact ⟨six,rfl,((x.decompose).mp h).2.2.2.2.2.2.2⟩

end Thirteen

end
end ACSP.Hurwitz.Words
