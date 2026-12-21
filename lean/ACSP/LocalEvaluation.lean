import ACSP.LocalIsotypic
import ACSP.SimpleCharacters
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! # Separating a finite-dimensional local factor by evaluation -/
namespace ACSP.ClassSet
open Weil Detection Picard Module
open scoped TensorProduct MonoidAlgebra
noncomputable section
variable {A G K X E : Type} [Group A] [Group G] [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup E] [Module K E]
    (v : Factor G A) (π : A →* X ≃ₗ[K] X) (τ : G →* E ≃ₗ[K] E)

def localMaps : Submodule K (E →ₗ[K] X) where
  carrier := {f | ∀ g y, f (τ g y) = π (v.incl g) (f y)}
  zero_mem' := by intro g y; simp
  add_mem' := by
    intro f h hf hh g y
    rw [LinearMap.add_apply,LinearMap.add_apply,hf g y,hh g y,map_add]
  smul_mem' := by
    intro c f hf g y
    rw [LinearMap.smul_apply,LinearMap.smul_apply,hf g y,map_smul]

def localEval : (localMaps v π τ) ⊗[K] E →ₗ[K] X :=
  TensorProduct.lift (localMaps v π τ).subtype

def localCoeff (φ : Dual K E) : (localMaps v π τ) ⊗[K] E →ₗ[K] localMaps v π τ :=
  TensorProduct.lift (LinearMap.smulRightₗ φ)

theorem localEval_onto (cover : copies v π τ = ⊤) : Function.Surjective (localEval v π τ) := by
  apply LinearMap.range_eq_top.mp
  rw [← cover]
  apply le_antisymm (fun x _ => cover.symm ▸ Submodule.mem_top)
  apply Submodule.span_le.mpr
  rintro _ ⟨l,_,eq,y,rfl⟩
  exact ⟨(⟨l,eq⟩ : localMaps v π τ) ⊗ₜ[K] y,rfl⟩

private def linearAction {H V : Type} [Group H] [AddCommGroup V] [Module K V]
    (σ : H →* V ≃ₗ[K] V) : Representation K H V where
  toFun g := (σ g).toLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' := by intro g h; rw [map_mul]; rfl

private theorem density {R M : Type} [Ring R] [Algebra K R] [AddCommGroup M]
    [Module R M] [Module K M] [IsScalarTower K R M] [IsSimpleModule R M]
    [FiniteDimensional K M] [IsAlgClosed K] (a : End K M) :
    ∃ r : R, toModuleEnd K M r = a := by
  let d : End (End R M) M := {
    toFun := a
    map_add' := map_add a
    map_smul' := by
      intro f x
      obtain ⟨c,h⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed K).2 f
      rw [Algebra.algebraMap_eq_smul_one] at h
      rw [← h]
      change a (c • x) = c • a x
      exact map_smul a c x }
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R := K) (M := M)
  obtain ⟨r,hr⟩ := jacobson_density d s
  exact ⟨r,(show a = toModuleEnd K M r from LinearMap.ext_on hs (fun x hx => hr x hx)).symm⟩

variable [FiniteDimensional K E]

theorem local_expansion (z : (localMaps v π τ) ⊗[K] E) :
    let b := finBasis K E
    ∑ i, (localCoeff v π τ (b.coord i) z) ⊗ₜ[K] b i = z := by
  let b := finBasis K E
  change ∑ i, (localCoeff v π τ (b.coord i) z) ⊗ₜ[K] b i = z
  induction z using TensorProduct.inductionOn with
  | tmul f x =>
    change ∑ i, ((b.repr x) i • f) ⊗ₜ[K] b i = f ⊗ₜ[K] x
    simp_rw [TensorProduct.smul_tmul]
    rw [← TensorProduct.tmul_sum,b.sum_repr]
  | add _ _ ha hb => simp only [map_add,TensorProduct.add_tmul,Finset.sum_add_distrib,ha,hb]

variable [Nontrivial E] [IsAlgClosed K]

theorem local_matrix (irr : ∀ U, Stable τ U → U ≠ ⊥ → U = ⊤) (a : End K E) :
    ∃ b : End K X, ∀ f : localMaps v π τ, ∀ y, f.val (a y) = b (f.val y) := by
  let σ := linearAction τ
  let ρ := linearAction (π.comp v.incl)
  have : σ.IsIrreducible := SimpleTrace.irreducible σ irr
  obtain ⟨r,hr⟩ := density (R := K[G]) (M := σ.asModule) (σ.asModuleEquiv.symm.toLinearMap.comp
    (a.comp σ.asModuleEquiv.toLinearMap))
  have eq : σ.asAlgebraHom r = a := LinearMap.ext fun y =>
    DFunLike.congr_fun hr (σ.asModuleEquiv.symm y)
  refine ⟨ρ.asAlgebraHom r,fun f y => ?_⟩
  rw [← eq]
  clear eq hr
  induction r using MonoidAlgebra.induction_on with
  | of g => rw [Representation.asAlgebraHom_of,Representation.asAlgebraHom_of]; exact f.property g y
  | add _ _ ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | smul _ _ ha => simp only [map_smul,LinearMap.smul_apply,ha]

theorem localCoeff_zero (irr : ∀ U, Stable τ U → U ≠ ⊥ → U = ⊤)
    (z : (localMaps v π τ) ⊗[K] E) (hz : localEval v π τ z = 0)
    (φ : Dual K E) : localCoeff v π τ φ z = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro y
  obtain ⟨b,hb⟩ := local_matrix v π τ irr (φ.smulRight y)
  suffices h : (localCoeff v π τ φ z).val y = b (localEval v π τ z) by
    rw [h,hz,map_zero]; rfl
  clear hz
  induction z using TensorProduct.inductionOn with
  | tmul f x =>
    change φ x • f.val y = b (f.val x)
    rw [← hb,LinearMap.smulRight_apply,map_smul]
  | add _ _ ha hb => simp only [map_add,Submodule.coe_add,LinearMap.add_apply,ha,hb]

theorem localEval_injective (irr : ∀ U, Stable τ U → U ≠ ⊥ → U = ⊤) :
    Function.Injective (localEval v π τ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have h := local_expansion v π τ z
  dsimp only at h
  simp only [localCoeff_zero v π τ irr z hz,TensorProduct.zero_tmul,Finset.sum_const_zero] at h
  exact h.symm

def localTensor (irr : ∀ U, Stable τ U → U ≠ ⊥ → U = ⊤) (cover : copies v π τ = ⊤) :
    (localMaps v π τ) ⊗[K] E ≃ₗ[K] X :=
  LinearEquiv.ofBijective (localEval v π τ)
    ⟨localEval_injective v π τ irr,localEval_onto v π τ cover⟩

end
end ACSP.ClassSet

