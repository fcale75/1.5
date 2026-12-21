import ACSP.RegularRationalValues

/-! # Regular functions on the points of a matrix group -/
namespace ACSP.Arithmetic.Principal
open Module MvPolynomial
noncomputable section
variable {F G I W V T : Type} [Field F] [NumberField F] [Group G]
    [AddCommGroup W] [Module F W] [AddCommGroup V] [Module F V]
    [Fintype T] [DecidableEq T]
    (ρ : G → W ≃+ W) (b : W ≃+ (T → ℚ))

def coefficients (F : Type) [Field F] [Module F W] (ρ : G → W ≃+ W) :
    Subalgebra F (G → F) :=
  Algebra.adjoin F {f | ∃ (u : Bool) (x : W) (l : W →ₗ[F] F),
    ∀ g, f g = l (ρ (if u then g⁻¹ else g) x)}

omit [NumberField F] in
theorem coefficient_mem (u : Bool) (x : W) (l : W →ₗ[F] F) :
    (fun g => l (ρ (if u then g⁻¹ else g) x)) ∈ coefficients F ρ :=
  Algebra.subset_adjoin ⟨u,x,l,fun _ => rfl⟩

theorem coefficients_le :
    coefficients F ρ ≤ rationalSubalgebra F (actionEntries ρ b) := by
  apply Algebra.adjoin_le
  rintro f ⟨u,x,l,e⟩
  intro φ
  let A := (φ.comp l.toAddMonoidHom).comp b.symm.toAddMonoidHom
  refine ⟨∑ i, (∑ j, C (b x j) * X (u,i,j)) * C (A (Pi.single i 1)),fun g => ?_⟩
  let a := if u then g⁻¹ else g
  let y := actionInBasis ρ b a (b x)
  have eq : φ (f g) = A y := by
    rw [e]
    change _ = φ (l (b.symm (b (ρ a (b.symm (b x))))))
    rw [b.symm_apply_apply,b.symm_apply_apply]
  rw [eq]
  have sum : (∑ i, y i • (Pi.single i 1 : T → ℚ)) = y := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← sum]
  simp only [map_sum,map_mul,eval_C,eval_X,map_rat_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  unfold y
  rw [rational_expansion]
  rfl

end
end ACSP.Arithmetic.Principal
