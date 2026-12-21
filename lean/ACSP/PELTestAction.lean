import ACSP.PELTestExtension

/-! # The centralizer of the CM field after arbitrary scalar extension -/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel NegativeLines
open scoped Matrix MatrixGroups TensorProduct
noncomputable section
variable (S : Type) [CommRing S] [Algebra ℚ S]
variable {F : Type} [Field F] [NumberField F]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
local notation "R" => S ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "V" => Fin 3 → S ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "M" => S ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
local notation "U" => GL (Fin 3) (S ⊗[ℚ] (QuadraticAlgebra F a 0))
local notation "MatR" => Matrix (Fin 3) (Fin 3) (S ⊗[ℚ] (QuadraticAlgebra F a 0))
variable (d : Fin 3 → Fˣ)

def fieldAction (z : E) : Module.End S (M) :=
  LinearMap.baseChange S (((LinearMap.lsmul E (Fin 3 → E)) z).restrictScalars ℚ)

theorem fieldAction_coordinates (z : E) (x : M) :
    testCoordinates S a (fieldAction S z x) =
      ((1:S) ⊗ₜ[ℚ] z) • testCoordinates S a x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add,map_add,map_add,hx,hy]
    funext i
    exact (mul_add _ _ _).symm
  | tmul c x =>
    rw [fieldAction,LinearMap.baseChange_tmul]
    funext i
    change c ⊗ₜ[ℚ] (z * x i) = ((1:S) ⊗ₜ[ℚ] z) * (c ⊗ₜ[ℚ] x i)
    rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul]

def onColumns {A : Type} [CommRing A] :
    GL (Fin 3) A ≃* ((Fin 3 → A) ≃ₗ[A] (Fin 3 → A)) :=
  GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)

section
omit [Algebra ℚ S]
variable {A W : Type} [CommRing A] [Module S A] [SMulCommClass S A A] [AddCommGroup W] [Module S W]
  (e : W ≃ₗ[S] (Fin 3 → A))

def columnAction : GL (Fin 3) A →* (W ≃ₗ[S] W) where
  toFun X := e.trans (LinearEquiv.trans ({
    toFun := onColumns X
    invFun := (onColumns X).symm
    left_inv := (onColumns X).left_inv
    right_inv := (onColumns X).right_inv
    map_add' := (onColumns X).map_add
    map_smul' := fun c v => Matrix.mulVec_smul X.val c v } : (Fin 3 → A) ≃ₗ[S] (Fin 3 → A)) e.symm)
  map_one' := by
    apply LinearEquiv.ext
    intro x
    change e.symm (onColumns 1 (e x)) = x
    rw [map_one]
    exact e.symm_apply_apply x
  map_mul' := by
    intro X Y
    apply LinearEquiv.ext
    intro x
    change e.symm (onColumns (X*Y) (e x)) = e.symm (onColumns X (e (e.symm (onColumns Y (e x)))))
    rw [map_mul,e.apply_symm_apply]
    rfl

theorem columnAction_apply (X : GL (Fin 3) A) (x : W) :
    e (columnAction S e X x) = X.val *ᵥ e x :=
  e.apply_symm_apply (onColumns X (e x))

theorem columnAction_range (g : W ≃ₗ[S] W)
    (lin : ∀ (r : A) (v : Fin 3 → A), e (g (e.symm (r • v))) = r • e (g (e.symm v))) :
    ∃ X : GL (Fin 3) A, columnAction S e X = g := by
  let u := e.symm.trans (g.trans e)
  let f : (Fin 3 → A) →ₗ[A] (Fin 3 → A) :=
    { toFun := u, map_add' := u.map_add, map_smul' := lin }
  let q := LinearEquiv.ofBijective f u.bijective
  obtain ⟨X,hX⟩ := onColumns.surjective q
  refine ⟨X,LinearEquiv.ext fun x => e.injective ?_⟩
  rw [columnAction_apply]
  change onColumns X (e x) = e (g x)
  rw [hX]
  change e (g (e.symm (e x))) = _
  rw [e.symm_apply_apply]

end

def testAction (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] :=
  columnAction S (A := S ⊗[ℚ] (QuadraticAlgebra F a 0)) (testCoordinates S a)

theorem testAction_coordinates (X : U) (x : M) :
    testCoordinates S a (testAction S a X x) = X.val *ᵥ testCoordinates S a x :=
  columnAction_apply S (A := (R)) (testCoordinates S a) X x

theorem testAction_injective : Function.Injective (testAction S a) := by
  intro X Y eq
  apply Units.ext
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨x,rfl⟩ := (testCoordinates S a).surjective v
  rw [← testAction_coordinates,← testAction_coordinates,eq]

theorem testAction_commutes (X : U) (z : E) (x : M) :
    testAction S a X (fieldAction S z x) = fieldAction S z (testAction S a X x) := by
  apply (testCoordinates S a).injective
  rw [testAction_coordinates,fieldAction_coordinates,fieldAction_coordinates,testAction_coordinates]
  exact map_smul (onColumns (A := (R)) X) ((1:S) ⊗ₜ[ℚ] z) (testCoordinates S a x)

theorem testAction_range (g : (M) ≃ₗ[S] (M))
    (comm : ∀ (z : E) x, g (fieldAction S z x) = fieldAction S z (g x)) :
    ∃ X : U, testAction S a X = g := by
  let e := testCoordinates S a
  apply columnAction_range S (A := (R)) e
  intro r v
  induction r using TensorProduct.inductionOn with
  | add r s hr hs =>
    have dist (w : V) : (r + s) • w = r • w + s • w :=
      funext fun i => add_mul r s (w i)
    rw [dist,map_add,map_add,map_add,hr,hs,dist]
  | tmul c z =>
    have h (w : V) : (c ⊗ₜ[ℚ] z) • w = c • (((1:S) ⊗ₜ[ℚ] z) • w) := by
      funext i
      change (c ⊗ₜ[ℚ] z) * w i = c • (((1:S) ⊗ₜ[ℚ] z) * w i)
      rw [← smul_mul_assoc,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [h,map_smul,map_smul,map_smul,h]
    obtain ⟨x,rfl⟩ := e.surjective v
    have act (x : M) : ((1:S) ⊗ₜ[ℚ] z) • e x = e (fieldAction S z x) :=
      (fieldAction_coordinates S z x).symm
    rw [act,e.symm_apply_apply,e.symm_apply_apply,comm,act]


end
end ACSP.Picard.Sim.Geometric
