import ACSP.AwayMultiplicity
import ACSP.ClassSubrepresentation

/-! # Character twists of smooth representations and of their tensor factors -/
namespace ACSP.ClassSet
open Filter Topology Weil Detection Picard Module
open scoped TensorProduct MonoidAlgebra
noncomputable section
variable {A G K X E : Type} [Group A] [Group G] [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup E] [Module K E]
    (v : Factor G A) (π : A →* X ≃ₗ[K] X) (τ : G →* E ≃ₗ[K] E)

variable (χ : A →* Kˣ)

def twistBy : A →* X ≃ₗ[K] X where
  toFun a := LinearEquiv.smulOfUnit (χ a) * π a
  map_one' := by
    ext x
    change (χ 1).val • π 1 x = x
    rw [map_one,Units.val_one,one_smul,map_one]; rfl
  map_mul' a b := by
    ext x
    change (χ (a*b)).val • π (a*b) x = (χ a).val • π a ((χ b).val • π b x)
    rw [map_mul,map_mul,Units.val_mul,LinearEquiv.mul_apply,mul_smul,map_smul]

theorem twistBy_apply (g : A) (x : X) : twistBy π χ g x = (χ g).val • π g x := rfl

theorem twistBy_simple (ir : ∀ W, Stable π W → W ≠ ⊥ → W = ⊤) :
    ∀ W, Stable (twistBy π χ) W → W ≠ ⊥ → W = ⊤ := by
  intro W st
  apply ir
  intro g x hx
  have h := W.smul_mem (χ g).val⁻¹ (st g x hx)
  rwa [twistBy_apply,inv_smul_smul₀ (χ g).ne_zero] at h

variable [TopologicalSpace A]

theorem twistBy_smooth (lc : IsLocallyConstant χ) (sm : Smooth π) :
    Smooth (twistBy π χ) := by
  intro x
  exact (lc.prodMk (sm x)).comp (fun b => b.1.val • b.2)

theorem twistBy_admissible (lc : IsLocallyConstant χ) (ad : Admissible π) :
    Admissible (twistBy π χ) := by
  intro U cp
  let V : OpenSubgroup A := ⟨χ.ker,lc.isOpen_fiber 1⟩
  have c : IsCompact ((U ⊓ V : OpenSubgroup A) : Set A) :=
    cp.inter_right (lc.isClosed_fiber 1)
  have := ad _ c
  apply Submodule.finiteDimensional_of_le (S₂ := fixedSpace π (U ⊓ V : OpenSubgroup A).toSubgroup)
  intro x hx g hg
  have h := hx g hg.1
  rwa [twistBy_apply,MonoidHom.mem_ker.mp (show g ∈ χ.ker from hg.2),Units.val_one,one_smul] at h

theorem IsTensorFactor.twisted (lc : IsLocallyConstant χ) (h : IsTensorFactor v π τ) :
    IsTensorFactor v (twistBy π χ) (twistBy τ (χ.comp v.incl)) := by
  obtain ⟨Y,ay,my,nt,η,sm,ad,ir,e,eq⟩ := h
  let ψ := χ.comp v.proj.ker.subtype
  have loc : IsLocallyConstant ψ := lc.comp_continuous continuous_subtype_val
  refine ⟨Y,ay,my,nt,ClassSet.twistBy η ψ,twistBy_smooth _ _ loc sm,
    twistBy_admissible _ _ loc ad,twistBy_simple _ _ ir,e,?_⟩
  intro a f x
  have decomp : χ a = ψ (awayPart v a) * (χ.comp v.incl) (v.proj a) := by
    change χ a = χ (awayPart v a).val * χ (v.incl (v.proj a))
    rw [← map_mul,awayPart_mul]
  rw [twistBy_apply,eq,twistBy_apply,twistBy_apply,decomp,Units.val_mul,mul_smul,
    ← TensorProduct.smul_tmul',TensorProduct.tmul_smul,map_smul,map_smul]

end
end ACSP.ClassSet
