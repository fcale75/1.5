import ACSP.UnaryTwists

/-!
# The integral group in the normalized coordinates

Gaussian elimination over a local ring shows that the two families
of unipotents fixing the ball generate the full conjugate of SL₂(O).
-/
namespace ACSP.Sp.Line
open Matrix
open scoped Matrix
noncomputable section
variable {P : Type*} [Field P] (O : Subring P)

def integralMatrices : Subgroup (SL P) where
  carrier := {g | ∀ i j, g.val i j ∈ O}
  one_mem' := by
    intro i j
    change (1 : Matrix (Fin 2) (Fin 2) P) i j ∈ O
    rw [one_apply]
    split <;> simp
  mul_mem' := by
    intro x y hx hy i j
    change (x.val * y.val) i j ∈ O
    rw [Matrix.mul_apply]
    exact O.sum_mem (fun l _ => O.mul_mem (hx i l) (hy l j))
  inv_mem' := by
    intro x hx i j
    change x.val.adjugate i j ∈ O
    rw [adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> first | exact hx _ _ | exact O.neg_mem (hx _ _)

theorem weyl_word (r : Pˣ) :
    n (-r.val) * nOpp r.inv * n (-r.val) = diag r * weyl P := by
  apply Subtype.ext
  change (n (-r.val)).val * (nOpp r.inv).val * (n (-r.val)).val = (diag r).val * (weyl P).val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [n,nOpp,diag,weyl,Matrix.mul_apply,Fin.sum_univ_two]

theorem gaussian (g : SL P) (r : Pˣ) (eq : g.val 0 0 = r.val) :
    nOpp (g.val 1 0 * r.inv) * diag r * n (r.inv * g.val 0 1) = g := by
  have d := g.property
  rw [det_fin_two,eq] at d
  apply Subtype.ext
  change (nOpp (g.val 1 0 * r.inv)).val * (diag r).val * (n (r.inv * g.val 0 1)).val = g.val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nOpp,diag,n,Matrix.mul_apply,Fin.sum_univ_two,eq]
  apply mul_left_cancel₀ r.ne_zero
  rw [sub_eq_iff_eq_add.mp d]
  field_simp
  ring

variable [IsLocalRing O]

theorem pivot_unit (g : SL P) (hg : g ∈ integralMatrices O) :
    IsUnit (⟨g.val 0 0,hg 0 0⟩ : O) ∨ IsUnit (⟨g.val 1 0,hg 1 0⟩ : O) := by
  let f (i j) : O := ⟨g.val i j,hg i j⟩
  have e : f 0 0 * f 1 1 + -(f 0 1 * f 1 0) = 1 := by
    apply Subtype.ext
    simpa only [det_fin_two,sub_eq_add_neg] using! g.property
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one e with h|h
  · exact Or.inl (isUnit_of_mul_isUnit_left h)
  exact Or.inr (isUnit_of_mul_isUnit_right ((IsUnit.neg_iff _).mp h))

theorem generate_integral (H : Subgroup (SL P))
    (up : ∀ r ∈ O, n r ∈ H) (lo : ∀ r ∈ O, nOpp r ∈ H) : integralMatrices O ≤ H := by
  have word (r : Pˣ) (hr : r.val ∈ O) (hi : r.inv ∈ O) : diag r * weyl P ∈ H := by
    rw [← weyl_word]
    exact H.mul_mem (H.mul_mem (up _ (O.neg_mem hr)) (lo _ hi)) (up _ (O.neg_mem hr))
  have hw : weyl P ∈ H := by
    have e : diag (1:Pˣ) = 1 := by
      apply Subtype.ext
      change _ = (1 : Matrix (Fin 2) (Fin 2) P)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diag,one_apply]
    simpa only [e,one_mul] using word 1 O.one_mem O.one_mem
  have step (g : SL P) (hg : g ∈ integralMatrices O)
      (unit : IsUnit (⟨g.val 0 0,hg 0 0⟩ : O)) : g ∈ H := by
    obtain ⟨r,hr⟩ := unit
    let b := Units.map O.subtype.toMonoidHom r
    have eq : g.val 0 0 = b.val := congrArg Subtype.val hr.symm
    have m : b.val ∈ O := r.val.property
    have i : b.inv ∈ O := r.inv.property
    have d : diag b ∈ H := by
      simpa using H.mul_mem (word b m i) (H.inv_mem hw)
    have l := lo _ (O.mul_mem (hg 1 0) i)
    have u := up _ (O.mul_mem i (hg 0 1))
    exact (gaussian g b eq) ▸ H.mul_mem (H.mul_mem l d) u
  intro g hg
  rcases pivot_unit O g hg with h|h
  · exact step _ hg h
  have wi : weyl P ∈ integralMatrices O := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [weyl]
  have m := (integralMatrices O).mul_mem wi hg
  have h' : IsUnit (⟨(weyl P * g).val 0 0,m 0 0⟩ : O) := by
    have e : (⟨(weyl P * g).val 0 0,m 0 0⟩ : O) = -⟨g.val 1 0,hg 1 0⟩ := by
      apply Subtype.ext
      change ((weyl P).val * g.val) 0 0 = -g.val 1 0
      simp [weyl,Matrix.mul_apply,Fin.sum_univ_two]
    rw [e]
    exact h.neg
  simpa using H.mul_mem (H.inv_mem hw) (step _ m h')

end
end ACSP.Sp.Line
