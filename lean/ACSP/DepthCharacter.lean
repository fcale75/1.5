import ACSP.Depth

/-!
# The trace character on the product of the principal subgroups

For the diagonal parameters (1,-1,0), the cross term in the product
law has integral trace after division by t, even at the first level.
We also construct the simultaneous Levi homomorphism in any bases.
-/
namespace ACSP.Depth
open Matrix Sp Shear
open scoped Matrix
noncomputable section

variable {P k L I G : Type*} [Field P] [Field k] [Group L] [Group G]
    {t n : ℕ} {O : Subring P}

theorem product (a : P) (m : ℕ) (X Y : Mat P) :
    g a m X * g a m Y = g a m (X + Y + a^(m+1) • (X * Y)) := by
  unfold g
  rw [Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,
    Matrix.mul_smul,smul_add,smul_add]
  abel

theorem entry {X : Mat P} (h : X ∈ integralMatrices O) (r s : Fin 3) : X r s ∈ O := by
  obtain ⟨Y,rfl⟩ := h
  exact (Y r s).property

namespace Level

variable [TopologicalSpace P] [TopologicalSpace L] (D : Level O I t n L)

theorem Y_mul (ht : (t:P) ≠ 0) (h l : L) (i : I) :
    D.Y (h*l) i = D.Y h i + D.Y l i + (t:P)^(n+1) • (D.Y h i * D.Y l i) := by
  have eq := map_mul (D.val i) h l
  rw [D.formula,D.formula,D.formula,product] at eq
  exact smul_right_injective _ (pow_ne_zero _ ht) (add_left_cancel eq)

theorem Y_cont [IsTopologicalRing P] (ht : (t:P) ≠ 0) (i : I) :
    Continuous (fun h => D.Y h i) := by
  have e : (fun h => D.Y h i) =
      fun h => ((t:P)^(n+1))⁻¹ • (D.val i h - 1) := by
    funext h
    rw [D.formula,g,add_sub_cancel_left,inv_smul_smul₀ (pow_ne_zero _ ht)]
  rw [e]
  have cont := D.cont i
  fun_prop

variable [Fintype I]

def weight (h : L) : P := ∑ i, (D.Y h i 0 0 - D.Y h i 1 1) / (t:P)

theorem error_integral (ht : (t:P) ≠ 0) (h l : L) :
    D.weight (h*l) - (D.weight h + D.weight l) ∈ O := by
  unfold weight
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply O.sum_mem
  intro i _
  let A := D.Y h i * D.Y l i
  have inO (r : Fin 3) : A r r ∈ O := by
    unfold A
    rw [Matrix.mul_apply]
    exact O.sum_mem (fun j _ => O.mul_mem (entry (D.integral h i) _ _) (entry (D.integral l i) _ _))
  have rhs : (t:P)^n * (A 0 0 - A 1 1) ∈ O :=
    O.mul_mem (O.pow_mem (show (t:P) ∈ O from (t:O).property) _) (O.sub_mem (inO 0) (inO 1))
  rw [D.Y_mul ht]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  convert rhs using 1
  unfold A
  rw [pow_succ]
  field_simp
  ring

variable {ψ : P → kˣ}

def character (ht : (t:P) ≠ 0) (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (trivial : ∀ z ∈ O, ψ z = 1) : L →* kˣ :=
  MonoidHom.mk' (fun h => ψ (D.weight h)) (by
    intro h l
    have e := trivial _ (D.error_integral ht h l)
    have f := add (D.weight (h*l) - (D.weight h + D.weight l)) (D.weight h + D.weight l)
    rw [sub_add_cancel,e,one_mul,add] at f
    exact f)

theorem character_lc [IsTopologicalRing P] (ht : (t:P) ≠ 0)
    (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (trivial : ∀ z ∈ O, ψ z = 1) (lc : IsLocallyConstant ψ) :
    IsLocallyConstant (D.character ht add trivial) := by
  apply lc.comp_continuous (f := D.weight)
  unfold weight
  have cont := D.Y_cont ht
  fun_prop

def factor (J : Factors P G I) (U : I → Mat P) (i : I) : L →* G :=
  (J.j i).comp (levi.comp ((MulAut.conj (asUnit (U i))).toMonoidHom.comp
    (D.val i).toHomUnits))

omit [Fintype I] in
theorem factor_value (J : Factors P G I) (U : I → Mat P) (i : I) (h : L) :
    D.factor J U i h = J.j i (levi (changeBasis (U i) (g (t:P) n (D.Y h i)))) := by
  rw [← D.formula,changeBasis]
  have e : asUnit (D.val i h) = (D.val i).toHomUnits h :=
    asUnit_eq ((D.val i).toHomUnits h)
  rw [e]
  rfl

omit [Fintype I] in
theorem product_mul (J : Factors P G I) (U : I → Mat P) (h l : L)
    (s : List I) (nd : s.Nodup) :
    (s.map (fun i => D.factor J U i (h*l))).prod =
      (s.map (fun i => D.factor J U i h)).prod * (s.map (fun i => D.factor J U i l)).prod := by
  induction s with
  | nil => simp
  | cons i s ih =>
    obtain ⟨outside,ns⟩ := List.nodup_cons.mp nd
    have cm : Commute (D.factor J U i l) (s.map (fun j => D.factor J U j h)).prod := by
      apply Commute.list_prod_right
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      rw [factor_value,factor_value]
      exact J.apart i j (fun e => outside (e.symm ▸ hj)) _ _
    simp only [List.map_cons,List.prod_cons,ih ns]
    simp only [map_mul,mul_assoc]
    rw [← mul_assoc (D.factor J U i l),cm.eq,mul_assoc]

def embed (J : Factors P G I) (U : I → Mat P) : L →* G :=
  MonoidHom.mk' (fun h => (Finset.univ.toList.map (fun i => D.factor J U i h)).prod)
    (fun h l => D.product_mul J U h l _ (Finset.nodup_toList _))

theorem embed_value (J : Factors P G I) (U : I → Mat P) (h : L) :
    D.embed J U h = (Finset.univ.toList.map
      (fun i => J.j i (levi (changeBasis (U i) (g (t:P) n (D.Y h i)))))).prod := by
  change (Finset.univ.toList.map (fun i => D.factor J U i h)).prod = _
  simp_rw [factor_value]

end Level
end
end ACSP.Depth
