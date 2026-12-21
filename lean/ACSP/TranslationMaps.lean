import ACSP.OrbitSpectrum

/-!
# Finite linear combinations of right translations of a space of functions

The subgroup R records the places that may occur in the operator.
All translations outside that set continue to commute with it.
-/
namespace ACSP.Balls
open ClassSet
noncomputable section
variable {T k G K : Type} [Field k] [Group T] [Group G] [Group K]
    {W : Submodule k (T → k)} {A B : W →ₗ[k] T → k} {R : Subgroup T}

def post (W : Submodule k (T → k)) :
    T →* (W →ₗ[k] T → k) ≃ₗ[k] (W →ₗ[k] T → k) where
  toFun t := (LinearEquiv.refl k W).arrowCongr (right k t)
  map_one' := by
    ext f y x
    change f y (x*1) = f y x
    rw [mul_one]
  map_mul' t u := by
    ext f y x
    change f y (x*(t*u)) = f y (x*t*u)
    rw [mul_assoc]

def operators (R : Subgroup T) (W : Submodule k (T → k)) :
    Submodule k (W →ₗ[k] T → k) :=
  Submodule.span k (Set.range (fun r : R => post W r.val W.subtype))

theorem operators_one (R : Subgroup T) (W : Submodule k (T → k)) :
    W.subtype ∈ operators R W :=
  Submodule.subset_span ⟨1,by simp⟩

theorem operators_post (h : A ∈ operators R W) {t : T} (ht : t ∈ R) :
    post W t A ∈ operators R W := by
  induction h using Submodule.span_induction with
  | mem A h =>
    obtain ⟨s,rfl⟩ := h
    exact Submodule.subset_span ⟨⟨t*s.val,R.mul_mem ht s.property⟩,by
      change post W (t*s.val) W.subtype = _
      rw [map_mul,LinearEquiv.mul_apply]⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul c _ _ a => rw [map_smul]; exact Submodule.smul_mem _ _ a

theorem operators_away (h : A ∈ operators R W) {i : G →* T}
    (comm : ∀ t ∈ R, ∀ g, Commute (i g) t) : A ∈ away i W := by
  apply (show operators R W ≤ away i W from ?_) h
  apply Submodule.span_le.mpr
  rintro _ ⟨s,rfl⟩
  exact Submodule.subset_span ⟨s.val,comm _ s.property,fun _ => rfl⟩

theorem operators_equivariant (h : A ∈ operators R W) {j : K →* T}
    (comm : ∀ t ∈ R, ∀ g, Commute (j g) t) (H : SimpleSpace (action k j) W)
    (g : K) (y : W) : A (H.act g y) = right k (j g) (A y) := by
  induction h using Submodule.span_induction with
  | mem A h =>
    obtain ⟨s,rfl⟩ := h
    funext x
    change y.val (x*s.val*j g) = y.val (x*j g*s.val)
    rw [mul_assoc,← (comm _ s.property g).eq,← mul_assoc]
  | zero => exact (map_zero (right k (j g))).symm
  | add _ _ _ _ a b => rw [LinearMap.add_apply,LinearMap.add_apply,a,b,map_add]
  | smul c _ _ a => rw [LinearMap.smul_apply,LinearMap.smul_apply,a,map_smul]

theorem operators_automorphic [TopologicalSpace T] [IsTopologicalGroup T] {Δ : Subgroup T}
    (h : A ∈ operators R W) (le : W ≤ functions k Δ) (y : W) : A y ∈ functions k Δ := by
  induction h using Submodule.span_induction with
  | mem A h =>
    obtain ⟨s,rfl⟩ := h
    exact translate (le y.property) s.val
  | zero => exact (functions k Δ).zero_mem
  | add _ _ _ _ a b => exact (functions k Δ).add_mem a b
  | smul c _ _ a => exact (functions k Δ).smul_mem c a

theorem orbit_preserves {i : G →* T} (h : B ∈ orbit ((post W).comp i) A)
    {u : T} (comm : ∀ g, Commute u (i g))
    {c : k} (eq : post W u A = c • A) : post W u B = c • B := by
  induction h using Submodule.span_induction with
  | mem B h =>
    obtain ⟨g,rfl⟩ := h
    change post W u (post W (i g) A) = c • post W (i g) A
    rw [← LinearEquiv.mul_apply,← map_mul,(comm g).eq,map_mul,LinearEquiv.mul_apply,eq,map_smul]
  | zero => rw [map_zero,smul_zero]
  | add _ _ _ _ a b => rw [map_add,a,b,smul_add]
  | smul r _ _ a => rw [map_smul,a,smul_comm]

end
end ACSP.Balls
