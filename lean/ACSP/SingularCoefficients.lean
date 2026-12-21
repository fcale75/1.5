import ACSP.SingularPeriods

/-! # Scalar extension in ordinary H¹ from finite coefficients

Choose finitely many paths whose normalized evaluations separate classes.
A left inverse to this evaluation map gives an interpolation formula, which
persists over the larger field by testing against every linear functional.
-/
namespace ACSP.Picard.Singular
open scoped unitInterval TensorProduct
noncomputable section
variable {Y : Type} [TopologicalSpace Y] (F k : Type) [Field F] [Field k] [Algebra F k]

theorem interpolation [Finite (H1 Y F)] :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → C(I,Y)) (v : ι → H1 Y F),
      ∀ x : H1 Y F, ∑ i, period F (p i) x • v i = x := by
  classical
  let ι := {x : H1 Y F // x ≠ 0}
  let : Fintype ι := Fintype.ofFinite ι
  have test (x : ι) : ∃ p : C(I,Y), period F p x.val ≠ 0 := by
    by_contra! h
    exact x.property (periods_detect F x.val h)
  choose p hp using test
  let E : H1 Y F →ₗ[F] (ι → F) := LinearMap.pi (fun i => period F (p i))
  have inj : Function.Injective E := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra ne
    exact hp ⟨x,ne⟩ (congrFun hx ⟨x,ne⟩)
  obtain ⟨L,hL⟩ := E.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨ι,inferInstance,p,fun i => L (Pi.basisFun F ι i),?_⟩
  intro x
  have e := congrArg L ((Pi.basisFun F ι).sum_repr (E x))
  simp only [map_sum,map_smul,Pi.basisFun_repr] at e
  exact e.trans (LinearMap.congr_fun hL x)

theorem project_period (φ : k →ₗ[F] F) (x : H1 Y k) :
    ∃ z : H1 Y F, ∀ p : C(I,Y), period F p z = φ (period k p x) := by
  obtain ⟨w,rfl⟩ := (boundary Y k).range.mkQ_surjective x
  let u : cocycles Y F := ⟨fun p => φ (w.val p), fun s => by rw [← map_add,w.property]⟩
  refine ⟨(boundary Y F).range.mkQ u,fun p => ?_⟩
  change φ (w.val p) - (φ (w.val (spoke (p 1))) - φ (w.val (spoke (p 0)))) =
    φ (w.val p - (w.val (spoke (p 1)) - w.val (spoke (p 0))))
  simp only [map_sub]

variable {ι : Type} [Fintype ι] (p : ι → C(I,Y)) (v : ι → H1 Y F)
    (recon : ∀ x : H1 Y F, ∑ i, period F (p i) x • v i = x)

include recon in
theorem extend_interpolation (x : H1 Y k) :
    ∑ i, period k (p i) x • extendClass k F Y (v i) = x := by
  apply sub_eq_zero.mp
  apply periods_detect k
  intro q
  apply (Module.forall_dual_apply_eq_zero_iff F _).mp
  intro φ
  obtain ⟨z,hz⟩ := project_period F k φ x
  have e := congrArg (period F q) (recon z)
  simp only [map_sum,map_smul,hz,smul_eq_mul] at e
  simp only [map_sub,map_sum,map_smul,extend_period,smul_eq_mul]
  simp_rw [mul_comm _ (algebraMap F k _),← Algebra.smul_def,map_smul,smul_eq_mul]
  simp_rw [mul_comm (period F q _)]
  exact sub_eq_zero.mpr e

def extendTensor (Y : Type) [TopologicalSpace Y] : k ⊗[F] H1 Y F →ₗ[k] H1 Y k :=
  (extendClass k F Y).liftBaseChange k

theorem extend_tmul (a : k) (x : H1 Y F) :
    extendTensor F k Y (a ⊗ₜ[F] x) = a • extendClass k F Y x :=
  LinearMap.liftBaseChange_tmul _ _ _ _

theorem extend_bijective [Finite (H1 Y F)] : Function.Bijective (extendTensor F k Y) := by
  classical
  obtain ⟨ι,inst,p,v,h⟩ := interpolation (Y := Y) F
  let L : H1 Y k →ₗ[k] k ⊗[F] H1 Y F :=
    ∑ i, (period k (p i)).smulRight ((1 : k) ⊗ₜ[F] v i)
  have form (x : H1 Y k) : L x = ∑ i, period k (p i) x ⊗ₜ[F] v i := by
    simp only [L,LinearMap.sum_apply,LinearMap.smulRight_apply,TensorProduct.smul_tmul',
      smul_eq_mul,mul_one]
  constructor
  · have left : L.comp (extendTensor F k Y) = LinearMap.id := by
      apply TensorProduct.AlgebraTensorModule.ext
      intro a x
      rw [LinearMap.comp_apply,extend_tmul,form,LinearMap.id_apply]
      simp only [map_smul,extend_period,smul_eq_mul]
      conv_rhs => rw [← h x,TensorProduct.tmul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [TensorProduct.tmul_smul,TensorProduct.smul_tmul',Algebra.smul_def,mul_comm]
    exact Function.LeftInverse.injective (g := L) (fun z => LinearMap.congr_fun left z)
  · intro x
    refine ⟨L x,?_⟩
    rw [form,map_sum]
    simp only [extend_tmul]
    exact extend_interpolation F k p v h x

def scalarExtension (Y : Type) [TopologicalSpace Y] [Finite (H1 Y F)] :
    k ⊗[F] H1 Y F ≃ₗ[k] H1 Y k :=
  LinearEquiv.ofBijective _ (extend_bijective F k)

end
end ACSP.Picard.Singular
