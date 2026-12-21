import ACSP.SphericalTransfer

/-! # An upper unipotent invariant functional which is an eigenvector for dilation -/
namespace ACSP.ClassSet.Neighbor
open Matrix SplitCoordinates Weil Filter
noncomputable section
variable {P k X : Type} [Field P] [Field k] [AddCommGroup X] [Module k X]
    {O : Subring P} (ρ : GL (Fin 2) P →* X ≃ₗ[k] X)

variable {ρ} {f : X →ₗ[k] k} {π : Pˣ}

def shift (ρ : GL (Fin 2) P →* X ≃ₗ[k] X) (π : Pˣ) : Module.End k (X →ₗ[k] k) where
  toFun f := f.comp (ρ (dilation π)).toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_apply (f : X →ₗ[k] k) (y : X) :
    shift ρ π f y = f (ρ (dilation π) y) := rfl

theorem invariant.shifted (hf : invariant ρ f) : invariant ρ (shift ρ π f) := by
  intro t y
  rw [shift_apply,← LinearEquiv.mul_apply,← map_mul,dilate_shear,map_mul,LinearEquiv.mul_apply,
    hf _ _,shift_apply]

theorem eigenline [IsAlgClosed k] (nf : f ≠ 0) (hf : invariant ρ f)
    {q a c : k} (nq : q ≠ 0)
    (eq : ∀ y, q * f (ρ (dilation π) (ρ (dilation π) y)) + c * f y =
      a * f (ρ (dilation π) y)) :
    ∃ g : X →ₗ[k] k, g ≠ 0 ∧ invariant ρ g ∧ ∃ t : k, ∀ y, g (ρ (dilation π) y) = t * g y := by
  let D := shift ρ π
  let W := Submodule.span k ({f,D f} : Set (X →ₗ[k] k))
  have l : f ∈ W := Submodule.subset_span (by simp)
  have r : D f ∈ W := Submodule.subset_span (by simp)
  have e : q • D (D f) + c • f = a • D f := LinearMap.ext eq
  have s : D (D f) ∈ W := by
    have m : q • D (D f) ∈ W := (eq_sub_of_add_eq e).symm ▸ W.sub_mem (W.smul_mem a r) (W.smul_mem c l)
    simpa only [inv_smul_smul₀ nq] using W.smul_mem q⁻¹ m
  have st : ∀ g ∈ W, D g ∈ W := by
    intro g hg
    obtain ⟨u,v,rfl⟩ := Submodule.mem_span_pair.mp hg
    rw [map_add,map_smul,map_smul]
    exact W.add_mem (W.smul_mem u r) (W.smul_mem v s)
  have : Nontrivial W := ⟨⟨⟨f,l⟩,0,fun h => nf (congrArg Subtype.val h)⟩⟩
  have : FiniteDimensional k W := FiniteDimensional.span_of_finite k ((Set.finite_singleton (D f)).insert f)
  let d : Module.End k W := D.restrict st
  obtain ⟨t,ht⟩ := @Module.End.exists_eigenvalue k W _ _ _ _ _ _ d
  obtain ⟨g,hg⟩ := ht.exists_hasEigenvector
  have eig : D g.val = t • g.val := congrArg Subtype.val hg.apply_eq_smul
  refine ⟨g.val,fun h => hg.2 (Subtype.ext h),?_,t,fun y => LinearMap.congr_fun eig y⟩
  obtain ⟨u,v,h⟩ := Submodule.mem_span_pair.mp g.property
  intro b y
  have H : invariant ρ (D f) := hf.shifted
  rw [← h,LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,hf b y,H b y]

end
end ACSP.ClassSet.Neighbor
