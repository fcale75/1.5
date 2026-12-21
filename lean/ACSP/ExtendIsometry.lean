import ACSP.DiagonalForm

/-!
# Extending quaternionic isometries to a completion

The coefficient map need not be central. Extend each column of
the operator, then check composition on the original basis.
Preservation of the form also only needs to be checked there.
-/
namespace ACSP.Hermitian
open Module
noncomputable section
variable {I D A : Type*} [Fintype I] [DecidableEq I] [Ring D] [Ring A] (f : D →+* A)

def extendLinear (g : (I → D) →ₗ[D] (I → D)) : (I → A) →ₗ[A] (I → A) :=
  (Pi.basisFun A I).constr ℤ fun i => f ∘ g (Pi.basisFun D I i)

theorem basis_map (i : I) : f ∘ (Pi.basisFun D I i) = Pi.basisFun A I i := by
  funext j
  simp [Pi.basisFun_apply,Pi.single_apply]

omit [DecidableEq I] in
theorem extend_basis (g : (I → D) →ₗ[D] (I → D)) (i : I) :
    extendLinear f g (Pi.basisFun A I i) = f ∘ g (Pi.basisFun D I i) :=
  (Pi.basisFun A I).constr_basis _ _ _

omit [DecidableEq I] in
theorem basis_expand {R : Type*} [Ring R] (v : I → R) : ∑ i, v i • Pi.basisFun R I i = v := by
    simpa only [Pi.basisFun_equivFun,LinearEquiv.refl_symm,LinearEquiv.refl_apply] using
      ((Pi.basisFun R I).equivFun_symm_apply v).symm

omit [DecidableEq I] in
theorem extend_point (g : (I → D) →ₗ[D] (I → D)) (x : I → D) :
    extendLinear f g (f ∘ x) = f ∘ g x := by
  rw [← basis_expand (f ∘ x)]
  have eq : g x = ∑ i, x i • g (Pi.basisFun D I i) := by
    simpa only [map_sum,map_smul] using congrArg g (basis_expand x).symm
  rw [eq]
  simp only [map_sum,map_smul,extend_basis]
  funext i
  simp [Finset.sum_apply]

omit [DecidableEq I] in
theorem extend_comp (g h : (I → D) →ₗ[D] (I → D)) :
    (extendLinear f g).comp (extendLinear f h) = extendLinear f (g.comp h) := by
  apply (Pi.basisFun A I).ext
  intro i
  rw [LinearMap.comp_apply,extend_basis,extend_point,extend_basis,LinearMap.comp_apply]

theorem extend_id : extendLinear f (LinearMap.id : (I → D) →ₗ[D] (I → D)) = LinearMap.id := by
  apply (Pi.basisFun A I).ext
  intro i
  rw [extend_basis,LinearMap.id_apply,LinearMap.id_apply,basis_map]

def extendEquiv : ((I → D) ≃ₗ[D] (I → D)) →* ((I → A) ≃ₗ[A] (I → A)) where
  toFun g := LinearEquiv.ofLinearMap (extendLinear f g.toLinearMap)
    (extendLinear f g.symm.toLinearMap)
    (by rw [extend_comp,LinearEquiv.comp_coe,LinearEquiv.symm_trans_self]; exact extend_id f)
    (by rw [extend_comp,LinearEquiv.comp_coe,LinearEquiv.self_trans_symm]; exact extend_id f)
  map_one' := LinearEquiv.toLinearMap_injective (extend_id f)
  map_mul' g h := LinearEquiv.toLinearMap_injective (extend_comp f _ _).symm

variable [StarRing D] [StarRing A] {H : Form D (I → D)} {L : Form A (I → A)}
    (compat : ∀ x y, L.h (f ∘ x) (f ∘ y) = f (H.h x y))

def extendGroup (compat : ∀ x y, L.h (f ∘ x) (f ∘ y) = f (H.h x y)) :
    H.group →* L.group :=
  ((extendEquiv f).comp H.group.subtype).codRestrict L.group (by
    intro g
    apply (L.preserves_iff (Pi.basisFun A I) _).mpr
    intro i j
    change L.h (extendLinear f g.val.toLinearMap _) (extendLinear f g.val.toLinearMap _) = _
    rw [extend_basis,extend_basis,compat,← basis_map f i,← basis_map f j,compat]
    exact congrArg f (g.property _ _))

theorem extendGroup_point (g : H.group) (x : I → D) :
    (extendGroup f compat g).val (f ∘ x) = f ∘ g.val x :=
  extend_point f _ _

theorem extendGroup_injective (inj : Function.Injective f) :
    Function.Injective (extendGroup f compat) := by
  intro g h e
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  funext i
  apply inj
  have eq := extendGroup_point f compat g x
  rw [e,extendGroup_point] at eq
  exact congrFun eq.symm i

end
end ACSP.Hermitian
