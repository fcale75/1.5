import ACSP.FullLayerMatrices

/-!
# Removing a local scalar up to sign

If c²(1+bx) = 1 with b in the maximal ideal, then c is integral.
At odd residue characteristic one of c+1 and 1−c is a unit.
Consequently c or −c is 1 modulo b, with no loss of depth.
-/
namespace ACSP.Balls
open Matrix Picard Sp.Line
noncomputable section

variable {P F : Type} [Field P] [Field F] {O : Subring P}
    {r : O →+* F} {b : O}

theorem scalar_sign (val : ∀ x : P, x ∈ O ∨ x⁻¹ ∈ O)
    (units : ∀ x, r x ≠ 0 → IsUnit x) (odd : (2:F) ≠ 0) (zero : r b = 0)
    (c : P) (x : O) (norm : c^2 * (1 + b*x : O).val = 1) :
    ∃ t : O, c = (1+b*t : O).val ∨ -c = (1+b*t : O).val := by
  obtain ⟨d,hd⟩ := (units (1+b*x) (by simp [zero])).exists_right_inv
  have sq : c^2 = d.val := by
    calc
      _ = c^2 * ((1+b*x : O).val * d.val) := by
        rw [← Subring.coe_mul,hd,Subring.coe_one,mul_one]
      _ = _ := by rw [← mul_assoc,norm,one_mul]
  have mem : c ∈ O := by
    rcases val c with h|h
    · exact h
    have ne : c ≠ 0 := by
      intro e
      simp [e] at norm
    have eq : c⁻¹ * d.val = c := by rw [← sq,pow_two,inv_mul_cancel_left₀ ne]
    exact eq ▸ O.mul_mem h d.property
  let a : O := ⟨c,mem⟩
  have ha : a^2 = d := Subtype.ext sq
  have near (y : O) (h : y^2 = d) (u : r (y+1) ≠ 0) : ∃ t : O, y = 1+b*t := by
    obtain ⟨z,hz⟩ := (units _ u).exists_right_inv
    refine ⟨-(x*d*z),?_⟩
    calc
      _ = 1 + (y-1)*((y+1)*z) := by rw [hz]; ring
      _ = 1 + (d-1)*z := by rw [← h]; ring
      _ = _ := by linear_combination z * hd
  by_cases h : r (a+1) = 0
  · have u : r (-a+1) ≠ 0 := by
      intro e
      apply odd
      rw [← one_add_one_eq_two,← map_one r,← map_add]
      have q : (1:O) + 1 = (a+1)+(-a+1) := by ring
      rw [q,map_add,h,e,zero_add]
    obtain ⟨t,ht⟩ := near (-a) (by rw [neg_sq,ha]) u
    exact ⟨t,Or.inr (congrArg Subtype.val ht)⟩
  obtain ⟨t,ht⟩ := near a ha h
  exact ⟨t,Or.inl (congrArg Subtype.val ht)⟩

theorem signed_entry (val : ∀ x : P, x ∈ O ∨ x⁻¹ ∈ O)
    (units : ∀ x, r x ≠ 0 → IsUnit x) (odd : (2:F) ≠ 0) (zero : r b = 0)
    (g : SL P) (c : P) (X : Matrix (Fin 2) (Fin 2) O)
    (eq : g.val = c • entry b X) :
    ∃ Y, g.val = entry b Y ∨ -g.val = entry b Y := by
  have det : (1 + b • X).det = 1 + b*(X.trace + b*X.det) := by
    simp [det_fin_two,trace_fin_two,one_apply]
    ring
  have norm := g.property
  rw [eq,det_smul,Fintype.card_fin,entry,← RingHom.map_det,det] at norm
  obtain ⟨t,ht⟩ := scalar_sign val units odd zero c _ norm
  let Y := t • (1 : Matrix (Fin 2) (Fin 2) O) + (1+b*t) • X
  have mul : (1+b*t : O).val • entry b X = entry b Y := by
    have id : (1+b*t) • (1+b • X) = 1+b • Y := by
      unfold Y
      rw [smul_add,smul_add,smul_comm (1+b*t) b,add_smul,one_smul,mul_smul,add_assoc]
    rw [entry,entry,← id]
    rfl
  refine ⟨Y,?_⟩
  rw [eq,← neg_smul]
  exact ht.imp (fun e => by rw [e,mul]) (fun e => by rw [e,mul])

end
end ACSP.Balls
