import ACSP.SimTorus

/-!
# Residue directions in the split group

The diagonal residue direction at (v,j) is the torus element with
entry 1+t^(2q+1)z at that position. The other entries and the
multiplier are one. The strictly upper directions belong to the
unitriangular subgroup.
-/
namespace ACSP.Picard.Sim
open Matrix
open scoped Matrix Classical
noncomputable section
variable {F I : Type} [Field F] {O : Subring F} {t q : ℕ} [Fact t.Prime]
    (h : InvertibleLevel ((t:O)^(q+1)))

theorem at_residue (v : I) (i j : Fin 3) (z : ZMod t) :
    (((blocks I _ h).residue v (single i j z)).2 v).val =
      1 + single i j ((t:F)^(2*q+1) * z.val) := by
  let D := blocks I _ h
  change D.matrix v (D.block v ((t:O)^q • liftMatrix O (single i j z))).val = _
  rw [D.at_block,entry_val]
  ext a b
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,RingHom.mapMatrix_apply,
    Matrix.map_apply,liftMatrix,Matrix.single_apply,Subring.subtype_apply]
  split_ifs
  · rw [Subring.coe_pow,Subring.coe_natCast,Subring.coe_mul,Subring.coe_pow,
      Subring.coe_natCast,Subring.coe_natCast,← mul_assoc,← pow_add,
      show q+1+q = 2*q+1 by omega]
  · simp

theorem off_residue (v : I) (i j : Fin 3) (z : ZMod t) {w : I} (ne : w ≠ v) :
    (((blocks I _ h).residue v (single i j z)).2 w).val = 1 :=
  (blocks I _ h).off_block _ _ ne

theorem above (v : I) (i j : Fin 3) (lt : i < j) :
    (blocks I _ h).residue v (single i j (1:ZMod t)) ∈ upper F I := by
  apply mem_upper.mpr
  refine ⟨(blocks I _ h).scalar_block _ _,fun w => ?_⟩
  by_cases e : w = v
  · subst w
    constructor
    · intro a b ba
      change b < a at ba
      rw [at_residue,Matrix.add_apply,Matrix.one_apply_ne ba.ne',Matrix.single_apply]
      split_ifs with eq
      · obtain ⟨rfl,rfl⟩ := eq
        exact (lt_asymm lt ba).elim
      · exact zero_add _
    · intro a
      rw [at_residue,Matrix.add_apply,Matrix.one_apply_eq,Matrix.single_apply]
      split_ifs with eq
      · obtain ⟨rfl,rfl⟩ := eq
        exact (lt_irrefl _ lt).elim
      · exact add_zero _
  · have eq : ((blocks I _ h).residue v (single i j (1:ZMod t))).2 w = 1 :=
      Units.ext (off_residue h v i j 1 e)
    rw [eq]
    exact (upperOnes (Fin 3) F).one_mem

variable [CharZero F]

def stepUnit (F : Type) [Field F] [CharZero F] (q : ℕ) (z : ZMod t) : Fˣ :=
  Units.mk0 (1 + (t:F)^(2*q+1) * z.val) (by
    exact_mod_cast (show 1 + t^(2*q+1) * z.val ≠ 0 by omega))

def direction (F : Type) [Field F] [CharZero F] (q : ℕ) (v : I) (i : Fin 3) (z : ZMod t) :
    Torus F I :=
  (1,fun w j => if w = v ∧ j = i then stepUnit F q z else 1)

theorem along (v : I) (i : Fin 3) (z : ZMod t) :
    (blocks I _ h).residue v (single i i z) = diag (direction F q v i z) := by
  refine Prod.ext ((blocks I _ h).scalar_block _ _) ?_
  funext w
  apply Units.ext
  change _ = (diagGL ((direction F q v i z).2 w)).val
  rw [diagGL_val]
  by_cases e : w = v
  · subst w
    rw [at_residue]
    ext a b
    by_cases ab : a = b
    · subst b
      by_cases ai : a = i
      · subst a; simp [direction,stepUnit]
      · simp [direction,ai,Ne.symm ai]
    · rw [Matrix.add_apply,Matrix.one_apply_ne ab,diagonal_apply_ne _ ab,Matrix.single_apply]
      simp [show ¬ (i = a ∧ i = b) from fun h => ab (h.1.symm.trans h.2)]
  · rw [off_residue _ _ _ _ _ e]
    simp [direction,e]

end
end ACSP.Picard.Sim
