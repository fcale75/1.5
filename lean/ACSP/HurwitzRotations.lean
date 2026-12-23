import ACSP.HurwitzPresentation

/-!
# Recovering the rotations from c and d

Use only relations among the four abstract rotations. The proof does
not depend on faithfulness of their representation by matrices.
-/
namespace ACSP.Hurwitz.Words
noncomputable section
variable {G D : Type} [Group G] [Group D]

theorem conjugates_iff {x y z : G} :
    x * y * x⁻¹ = z ↔ x * y = z * x := by
  rw [mul_inv_eq_iff_eq_mul]

set_option maxHeartbeats 1800000 in
theorem rotational_identities (i r u c : G)
    (i4 : i ^ 4 = 1) (i2 : i ^ 2 = r ^ 3) (ir : (i*r) ^ 3 = 1)
    (u2 : u ^ 2 = 1) (c3 : c ^ 3 = 1) (uc : (u*c) ^ 3 = 1)
    (rc : Commute r c)
    (ur : u * r * u⁻¹ = i * r ^ 4 * i)
    (ci : c * i * c⁻¹ = r * i * r⁻¹) :
    let d := c⁻¹ * u * r⁻¹
    d ^ 3 = 1 ∧ d⁻¹ * c⁻¹ * d * c⁻¹ * d * c⁻¹ * d⁻¹ = i ∧
    d⁻¹ * c * d * c * d⁻¹ = r ∧ d * c⁻¹ * d⁻¹ * c = u := by
  let q := c⁻¹ * u
  let d := q * r⁻¹
  have ui : u⁻¹ = u := invol_inv u2
  have qinv : q⁻¹ = u * c := by rw [show q = _ from rfl,mul_inv_rev,ui,inv_inv]
  have q3 : q ^ 3 = 1 := by rw [← inv_eq_one,← inv_pow,qinv,uc]
  have r3 : r ^ 3 * i = i⁻¹ := by
    apply mul_right_cancel (b := i)
    rw [← i2,← pow_succ,← pow_succ,i4,inv_mul_cancel]
  have ur' : u * r * u⁻¹ = i * r * i⁻¹ := by
    rw [ur,show r ^ 4 = r * r ^ 3 from pow_succ' _ _,← mul_assoc i, mul_assoc (i*r),r3]
  have urinv : u * r⁻¹ * u⁻¹ = i * r⁻¹ * i⁻¹ := by
    simpa only [mul_inv_rev,inv_inv,mul_assoc] using congrArg Inv.inv ur'
  have sand : i⁻¹ * r⁻¹ * i⁻¹ = r * i * r := by
    apply mul_left_cancel (a := i * r * i)
    rw [show i * r * i * (r * i * r) = (i*r)^3 by simp only [pow_succ,pow_zero,one_mul,mul_assoc],ir]
    group
  have swap : i * r⁻¹ * i⁻¹ = i⁻¹ * r⁻¹ * i := by
    have e : Commute (i ^ 2) r⁻¹ := i2.symm ▸ ((Commute.refl r).pow_left 3).inv_right
    calc
      _ = i⁻¹ * (i ^ 2 * r⁻¹) * i⁻¹ := by group
      _ = _ := by rw [e.eq]; group
  have other : i * r⁻¹ * i⁻¹ = r * i * r * r ^ 3 := by
    rw [← sand,← i2,swap]; group
  have l : u * c⁻¹ * u * c = c * u * c⁻¹ := by
    have e : u * c⁻¹ * u = c * u * c := by
      calc
        _ = (u * c * u)⁻¹ := by rw [mul_inv_rev,mul_inv_rev,ui,mul_assoc]
        _ = _ := by
          apply mul_left_cancel (a := u * c * u)
          rw [mul_inv_cancel,← uc]; simp only [pow_succ,pow_zero,one_mul,mul_assoc]
    rw [e,mul_assoc (c*u),← sq,cubic_inv c3]
  have qc : q * c⁻¹ * q⁻¹ * c = u := by
    rw [qinv,show q = c⁻¹ * u from rfl]
    calc
      _ = c⁻¹ * (u * c⁻¹ * u * c) * c := by group
      _ = _ := by rw [l]; group
  have qc' : q⁻¹ * c⁻¹ * q * c⁻¹ = (c * u * c⁻¹) * c := by
    rw [← l,qinv,show q = c⁻¹ * u from rfl,mul_assoc (u*c⁻¹*u),← sq,cubic_inv c3]
    group
  have rinv : r⁻¹ * c * r = c := by rw [rc.inv_left.eq]; group
  have rinv' : r⁻¹ * c⁻¹ * r = c⁻¹ := by rw [rc.inv_left.inv_right.eq]; group
  change d ^ 3 = 1 ∧ d⁻¹ * c⁻¹ * d * c⁻¹ * d * c⁻¹ * d⁻¹ = i ∧
    d⁻¹ * c * d * c * d⁻¹ = r ∧ d * c⁻¹ * d⁻¹ * c = u
  refine ⟨?_,?_,?_,?_⟩
  · calc
      d ^ 3 = (q * r⁻¹ * q⁻¹) * (q⁻¹ * r⁻¹ * q) * r⁻¹ := by
        have e : q⁻¹ * q⁻¹ = q := by rw [← sq,inv_pow,cubic_inv q3,inv_inv]
        unfold d
        simp only [pow_succ,pow_zero,one_mul,← mul_assoc]
        rw [mul_assoc (q * r⁻¹) q⁻¹ q⁻¹,e]
      _ = (c⁻¹ * (u * r⁻¹ * u⁻¹) * c) * (u * r⁻¹ * u⁻¹) * r⁻¹ := by
        have a : q * r⁻¹ * q⁻¹ = c⁻¹ * (u * r⁻¹ * u⁻¹) * c := by unfold q; group
        rw [a,show q⁻¹ * r⁻¹ * q = q⁻¹ * r⁻¹ * (q⁻¹)⁻¹ by rw [inv_inv],qinv]
        rw [show u * c * r⁻¹ * (u * c)⁻¹ = u * (c * r⁻¹ * c⁻¹) * u⁻¹ by group,
          rc.symm.inv_right.mul_inv_cancel]
      _ = (r⁻¹ * (i * r⁻¹ * i⁻¹) * r) * (i * r⁻¹ * i⁻¹) * r⁻¹ := by
        have h : Commute (r * c⁻¹) i := by
          have w : Commute (r⁻¹ * c) i := by
            apply conjugates_iff.mp
            rw [show r⁻¹ * c * i * (r⁻¹ * c)⁻¹ = r⁻¹ * (c * i * c⁻¹) * r by group,ci]
            group
          simpa only [mul_inv_rev,inv_inv,rc.inv_right.eq] using w.inv_left
        have e := ((h.mul_right ((Commute.refl r).mul_left rc.symm.inv_left).inv_right).mul_right
          h.inv_right).mul_inv_cancel
        rw [urinv]
        have a : c⁻¹ * (i * r⁻¹ * i⁻¹) * c = r⁻¹ * (i * r⁻¹ * i⁻¹) * r := by
          calc
            _ = r⁻¹ * (r * c⁻¹ * (i * r⁻¹ * i⁻¹) * (r * c⁻¹)⁻¹) * r := by group
            _ = _ := by rw [e]
        rw [a]
      _ = i * (r ^ 3 * r ^ 3) * i * r ^ 3 := by rw [other]; group
      _ = 1 := by rw [← i2,← pow_add,i4,mul_one]; rw [← sq,← pow_add,i4]
  · calc
      _ = r * (q⁻¹ * c⁻¹ * q * c⁻¹) * r⁻¹ * (q * c⁻¹ * q⁻¹) := by
        unfold d
        have e : (q * r⁻¹)⁻¹ * c⁻¹ * (q * r⁻¹) * c⁻¹ =
            r * (q⁻¹ * c⁻¹ * q * c⁻¹) * r⁻¹ := by
          rw [mul_inv_rev,inv_inv]
          simp only [← mul_assoc]
          rw [rc.inv_left.inv_right.right_comm]
        rw [e,mul_inv_rev q,inv_inv]
        simp only [← mul_assoc]
        rw [mul_assoc _ r⁻¹ c⁻¹,rc.inv_left.inv_right.eq]
        group
      _ = r * (c * u * c⁻¹) * r⁻¹ * (c * u * c⁻¹) := by
        rw [qc',← mul_assoc r _ c,rc.symm.inv_right.right_comm]
        have a : q * c⁻¹ * q⁻¹ = u * c⁻¹ := by rw [← qc]; group
        rw [a]; group
      _ = c * (r * (u * r⁻¹ * u⁻¹)) * c⁻¹ := by
        rw [ui]
        simp only [← mul_assoc]
        rw [rc.eq,rc.inv_left.inv_right.symm.right_comm]
        group
      _ = r * (r * (i * r⁻¹ * i⁻¹)) * r⁻¹ := by
        rw [urinv]
        have h : Commute (r⁻¹*c) i := by
          apply conjugates_iff.mp
          rw [show r⁻¹ * c * i * (r⁻¹ * c)⁻¹ = r⁻¹ * (c * i * c⁻¹) * r by group,ci]
          group
        have hr := ((Commute.refl r).inv_left.mul_left rc.symm)
        have e := (hr.mul_right ((h.mul_right hr.inv_right).mul_right h.inv_right)).mul_inv_cancel
        calc
          _ = r * ((r⁻¹*c) * (r * (i * r⁻¹ * i⁻¹)) * (r⁻¹*c)⁻¹) * r⁻¹ := by group
          _ = _ := by rw [e]
      _ = i := by
        rw [other,show r * (r * (r * i * r * r ^ 3)) * r⁻¹ = r^3 * i * r^3 by
          simp only [pow_succ,pow_zero,one_mul,← mul_assoc,mul_inv_cancel_right],← i2]
        rw [← pow_succ,← pow_add,show 2 + 1 + 2 = 4 + 1 by decide,pow_succ,i4,one_mul]
  · calc
      _ = r * (q⁻¹ * c * q) * (r⁻¹ * c * r) * q⁻¹ := by unfold d; group
      _ = r * (u*c)^3 := by
        rw [rinv,qinv,show q = c⁻¹ * u from rfl,pow_succ,sq]
        group
      _ = r := by rw [uc,mul_one]
  · calc
      _ = q * (r⁻¹ * c⁻¹ * r) * q⁻¹ * c := by unfold d; group
      _ = u := by rw [rinv',qc]

end
end ACSP.Hurwitz.Words
