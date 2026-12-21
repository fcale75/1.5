import ACSP.SurfacePoints
import ACSP.SimilitudeLevels

/-!
# The rational group of unitary similitudes

The multiplier is a rational scalar. The matrix equation is written
in the chosen basis of the Hermitian plane and its orthogonal line.
Every conjugate of the full principal subgroup at the split prime
meets the rational group in a torsion-free subgroup.
-/
namespace ACSP.Picard.Sim
open Matrix Shear
open scoped Matrix
noncomputable section
variable {K : Type} [Field K] [StarRing K] [Algebra ℚ K]
    {I : Type} {t q : ℕ} [Fact t.Prime]

def preservesUpTo (H : Mat K) (x : Pairs K) : Prop :=
  x.2.valᵀ * H * (starRingEnd K).mapMatrix x.2.val = (algebraMap ℚ K x.1.val) • H

theorem preserves_mul {H : Mat K} (x y : Pairs K) (hx : preservesUpTo H x) :
    (x*y).2.valᵀ * H * (starRingEnd K).mapMatrix (x*y).2.val =
      (algebraMap ℚ K x.1.val) • (y.2.valᵀ * H * (starRingEnd K).mapMatrix y.2.val) := by
  unfold preservesUpTo at hx
  rw [Prod.snd_mul,Units.val_mul,transpose_mul,map_mul]
  rw [mul_assoc _ _ H,← mul_assoc _ _ ((starRingEnd K).mapMatrix y.2.val),
    mul_assoc y.2.valᵀ,hx,Matrix.mul_smul,Matrix.smul_mul]

def GU (H : Mat K) : Subgroup (Pairs K) where
  carrier := {x | preservesUpTo H x}
  one_mem' := by simp [preservesUpTo]
  mul_mem' := by
    intro x y hx hy
    change preservesUpTo H y at hy
    change preservesUpTo H (x*y)
    unfold preservesUpTo at hy ⊢
    rw [preserves_mul x y hx,hy,Prod.fst_mul,Units.val_mul,map_mul,mul_smul]
  inv_mem' := by
    intro x hx
    change preservesUpTo H x⁻¹
    unfold preservesUpTo
    have eq := preserves_mul x x⁻¹ hx
    rw [mul_inv_cancel,Prod.snd_one,Units.val_one,transpose_one,map_one,one_mul,mul_one] at eq
    rw [Prod.fst_inv,Units.val_inv_eq_inv_val,map_inv₀]
    have h := congrArg (fun Y => (algebraMap ℚ K x.1.val)⁻¹ • Y) eq
    rw [inv_smul_smul₀ ((map_ne_zero (algebraMap ℚ K)).mpr x.1.ne_zero)] at h
    exact h.symm

theorem addScalar_injective : Function.Injective (addScalar t I) := by
  intro x y h
  refine Prod.ext (Units.ext ?_) (funext fun i => congrArg (fun g => g.2 (some i)) h)
  have eq := congrArg (blockMap none) h
  rw [scalar_block,scalar_block] at eq
  simpa using congrArg (fun A : Mat ℚ_[t] => A 0 0) eq

theorem full_torsion {g : GroupAt ℚ_[t] I} (hg : g ∈ fullLevel t I q)
    (fin : IsOfFinOrder g) : g = 1 := by
  obtain ⟨n,pos,e⟩ := isOfFinOrder_iff_pow_eq_one.mp fin
  apply addScalar_injective
  rw [map_one]
  exact principal_torsion hg pos (by rw [← map_pow,e,map_one])

omit [StarRing K] [Algebra ℚ K] in
theorem split_torsion (σ : I → K →+* ℚ_[t]) (C : I → GL (Fin 3) ℚ_[t]) (i : I)
    (a : GroupAt ℚ_[t] I) (x : Pairs K) (hx : IsOfFinOrder x)
    (hg : a⁻¹ * atSplit σ C x * a ∈ fullLevel t I q) : x = 1 := by
  let f := (MulAut.conj a⁻¹).toMonoidHom.comp (atSplit σ C)
  have eq : f x = a⁻¹ * atSplit σ C x * a := by simp [f]
  obtain ⟨n,pos,e⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  have one : f x = 1 := full_torsion (q := q) (eq.symm ▸ hg)
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,by rw [← map_pow,e,map_one]⟩)
  exact ((MulAut.conj a⁻¹).injective.comp (atSplit_injective σ C i))
    (one.trans (map_one f).symm)

end
end ACSP.Picard.Sim

