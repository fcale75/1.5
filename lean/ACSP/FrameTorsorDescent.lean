import ACSP.PullFrameGenerator
import ACSP.TorsorSectionDescent
import ACSP.CechIndexComparison

/-! # Translation invariants via functions on a trivializing open -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X : Scheme.{0}} {M P : X.Modules} {U V W : X.Opens}

open TensorProduct
variable {Y : Scheme.{0}} (f : Y ⟶ X) {G : Type}

theorem function_descent {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] (σ : G → S →+* S)
    (graphs : S ⊗[R] S → G → S) (inj : Function.Injective graphs)
    (formula : ∀ a b g, graphs (a ⊗ₜ[R] b) g = a * σ g b)
    {x : S} (h : ∀ g, σ g x = x) : ∃ y : R, algebraMap R S y = x := by
  have eq : (1:S) ⊗ₜ[R] x = x ⊗ₜ[R] (1:S) := by
    apply inj
    funext g
    rw [formula,formula,h,map_one,mul_one,one_mul]
  have sq : (1:S) ⊗ₜ[R] (x ⊗ₜ[R] (1:R)) =
      (TensorProduct.mk R S R 1).lTensor S (x ⊗ₜ[R] (1:R)) := by
    apply (TensorProduct.assoc R S S R).symm.injective
    simp only [LinearMap.lTensor_tmul,TensorProduct.mk_apply,TensorProduct.assoc_symm_tmul,eq]
  obtain ⟨y,hy⟩ := section_equalizer _ sq
  have z := congrArg (TensorProduct.rid R S) hy
  rw [TensorProduct.rid_tmul,TensorProduct.rid_tmul,one_smul,Algebra.smul_def,mul_one] at z
  exact ⟨y,z⟩

abbrev pull (M : X.Modules) : M ⟶ directImage M f :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M

theorem pull_smul (a : Γ(X,U)) (e : Γ(M,U)) :
    pullSection f M U (a • e) = f.app U a • pullSection f M U e :=
  (pull f M).app_smul a e

/-- On an affine open one needs the action on functions and injectivity
of restriction to the graphs of translations in the fiber product. -/
def onFunctions (M : X.Modules) (act : G → (directImage M f ⟶ directImage M f))
    (U : X.Opens) : Prop :=
  let _ := (f.app U).hom.toAlgebra
  let S := Γ(Y,f ⁻¹ᵁ U)
  Module.FaithfullyFlat Γ(X,U) S ∧
  ∃ (σ : G → S →+* S) (graphs : S ⊗[Γ(X,U)] S → G → S), Function.Injective graphs ∧
    (∀ a b g, graphs (a ⊗ₜ[Γ(X,U)] b) g = a * σ g b) ∧
    ∀ g (a : S) (x : Γ((Scheme.Modules.pullback f).obj M,f ⁻¹ᵁ U)),
      (act g).app U (a • x) = σ g a • (show Γ((Scheme.Modules.pullback f).obj M,f ⁻¹ᵁ U)
        from (act g).app U x)

variable {f} {act : G → (directImage M f ⟶ directImage M f)}

theorem onFunctions.injective (h : onFunctions f M act U) {e : Γ(M,U)} (he : FrameOn M U e) :
    Function.Injective ((pull f M).app U) := by
  let _ := (f.app U).hom.toAlgebra
  have flat : Module.FaithfullyFlat Γ(X,U) Γ(Y,f ⁻¹ᵁ U) := h.1
  have gen : TensorFrame.Generator Γ(X,U) e := by
    have b := he U le_rfl
    unfold res at b
    change TensorFrame.Generator Γ(X,U) (M.presheaf.map (𝟙 (.op U)) e) at b
    rw [M.presheaf.map_id] at b
    exact b
  intro x y eq
  obtain ⟨a,rfl⟩ := gen.2 x
  obtain ⟨b,rfl⟩ := gen.2 y
  change pullSection f M U (a • e) = pullSection f M U (b • e) at eq
  rw [pull_smul,pull_smul] at eq
  have ab := (pull_generator f he).1 eq
  exact congrArg (fun c : Γ(X,U) => c • e)
    (FaithfulSMul.algebraMap_injective Γ(X,U) Γ(Y,f ⁻¹ᵁ U) ab)

theorem onFunctions.descend (h : onFunctions f M act U) {e : Γ(M,U)} (he : FrameOn M U e)
    (fix : ∀ g, pull f M ≫ act g = pull f M)
    (x : Γ(directImage M f,U)) (hx : ∀ g, (act g).app U x = x) :
    ∃ y, (pull f M).app U y = x := by
  let _ := (f.app U).hom.toAlgebra
  obtain ⟨flat,σ,graphs,inj,formula,semilinear⟩ := h
  have basis := pull_generator f he
  obtain ⟨a,ha⟩ := basis.2 x
  change a • pullSection f M U e = x at ha
  have fixed (g : G) : σ g a = a := by
    apply basis.1
    have fe : (act g).app U (pullSection f M U e) = pullSection f M U e :=
      congrArg (fun j : M ⟶ directImage M f => j.app U e) (fix g)
    have eq := semilinear g a (pullSection f M U e)
    rw [ha,fe,hx] at eq
    exact eq.symm.trans ha.symm
  obtain ⟨b,hb⟩ := function_descent σ graphs inj formula fixed
  refine ⟨b • e,?_⟩
  change pullSection f M U (b • e) = x
  rw [pull_smul,show f.app U b = a from hb,ha]

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
