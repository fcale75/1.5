import ACSP.HurwitzPairCount

/-! # Splitting off the hyperbolic pair -/
namespace ACSP.Hurwitz.SymplecticCount
noncomputable section
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
  (B : LinearMap.BilinForm F V)
variable (e : Pair B) (alt : B.IsAlt)

def perp : Submodule F V := (B e.val.1).ker ⊓ (B e.val.2).ker

theorem perp_iff (v : V) : v ∈ perp B e ↔ B e.val.1 v = 0 ∧ B e.val.2 v = 0 := Iff.rfl

def spanPart (u : F × F) : V := u.1 • e.val.1 + u.2 • e.val.2

def coeff (v : V) : F × F := (-B e.val.2 v,B e.val.1 v)

include alt in
theorem coeff_span (u : F × F) : coeff B e (spanPart B e u) = u := by
  have rev := alt.neg_eq e.val.1 e.val.2
  rw [e.property] at rev
  simp [coeff,spanPart,map_add,map_smul,alt.self_eq_zero,e.property,← rev]

include alt in
theorem subtract_mem (v : V) : v - spanPart B e (coeff B e v) ∈ perp B e := by
  have h := coeff_span B e alt (coeff B e v)
  simp only [coeff,Prod.mk.injEq,neg_inj] at h
  rw [perp_iff,map_sub,map_sub]
  exact ⟨sub_eq_zero.mpr h.2.symm,sub_eq_zero.mpr h.1.symm⟩

def splitPair : V ≃ (F × F) × perp B e where
  toFun v := (coeff B e v,⟨_,subtract_mem B e alt v⟩)
  invFun u := u.2.val + spanPart B e u.1
  left_inv _ := sub_add_cancel _ _
  right_inv := by
    rintro ⟨c,v,hv⟩
    obtain ⟨h,k⟩ := (perp_iff B e v).mp hv
    have eq : coeff B e (v + spanPart B e c) = c := by
      simp only [coeff,map_add,h,k,zero_add]
      exact coeff_span B e alt c
    exact Prod.ext eq (Subtype.ext (by
      change v + spanPart B e c - spanPart B e (coeff B e (v + spanPart B e c)) = v
      rw [eq,add_sub_cancel_right]))

end
end ACSP.Hurwitz.SymplecticCount
