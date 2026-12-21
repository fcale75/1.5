import ACSP.SeveralPlaces

/-!
# Transfer of the operator to the second simple space

Replace each translate by the conjugate translate, and each
coefficient by its Frobenius image. This construction applies to
the entire operator, so its support remains at the chosen places.
-/
namespace ACSP.Balls
open ClassSet
noncomputable section
variable {T k : Type} [Field k] [Group T]
    {W Z : Submodule k (T → k)} {A : W →ₗ[k] T → k} {R : Subgroup T}

theorem transfer_operator (op : A ∈ operators R W)
    (θ : T ≃* T) (pres : ∀ s ∈ R, θ.symm s ∈ R) (α : k ≃+* k)
    (e : W → Z) (tw : ∀ y t, (e y).val t = α (y.val (θ t))) :
    ∃ B ∈ operators R Z, ∀ y t, B (e y) t = α (A y (θ t)) := by
  induction op using Submodule.span_induction with
  | mem A h =>
    obtain ⟨s,rfl⟩ := h
    refine ⟨post Z (θ.symm s.val) Z.subtype,
      operators_post (operators_one _ _) (pres _ s.property),?_⟩
    intro y t
    change (e y).val (t*θ.symm s.val) = α (y.val (θ t*s.val))
    rw [tw,map_mul,θ.apply_symm_apply]
  | zero => exact ⟨0,Submodule.zero_mem _,fun _ _ => (map_zero α).symm⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨B,o,h⟩ := h₁
    obtain ⟨C,p,g⟩ := h₂
    exact ⟨B+C,Submodule.add_mem _ o p,fun y t => by
      simp only [LinearMap.add_apply,Pi.add_apply,h,g,map_add]⟩
  | smul a _ _ h =>
    obtain ⟨B,o,g⟩ := h
    exact ⟨α a • B,Submodule.smul_mem _ _ o,fun y t => by
      simp only [LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,g,map_mul]⟩

theorem twisted_operator (op : A ∈ operators R W) (ne : A ≠ 0)
    (θ : T ≃* T) (pres : ∀ s ∈ R, θ.symm s ∈ R) (α : k ≃+* k)
    (tw : ∀ z, z ∈ Z ↔ ∃ w ∈ W, z = fun t => α (w (θ t))) {s : T} (mem : s ∈ R) :
    ∃ B ∈ operators R Z, B ≠ 0 ∧ ∀ g h : T, θ g * s = s * h →
      ∀ c : k, post W h A = c • A → post Z g B = α c • B := by
  let e : W → Z := fun y => ⟨_,(tw _).mpr ⟨_,y.property,rfl⟩⟩
  have onto : Function.Surjective e := by
    intro z
    obtain ⟨w,hw,eq⟩ := (tw _).mp z.property
    exact ⟨⟨w,hw⟩,Subtype.ext eq.symm⟩
  obtain ⟨C,hc,eq⟩ := transfer_operator op θ pres α e (fun _ _ => rfl)
  have nz : C ≠ 0 := by
    intro zero
    apply ne
    ext y t
    obtain ⟨x,rfl⟩ := θ.surjective t
    apply α.injective
    rw [← eq,zero]
    exact (map_zero α).symm
  refine ⟨post Z (θ.symm s) C,operators_post hc (pres _ mem),
    (post Z _).map_ne_zero_iff.mpr nz,?_⟩
  intro g h conj c ev
  ext z t
  obtain ⟨y,rfl⟩ := onto z
  change C (e y) (t*g*θ.symm s) = α c * C (e y) (t*θ.symm s)
  have act : A y (θ t*s*h) = c * A y (θ t*s) :=
    congrFun (DFunLike.congr_fun ev y) (θ t*s)
  rw [eq,eq,map_mul θ,map_mul θ,map_mul θ,θ.apply_symm_apply,mul_assoc,conj,
    ← mul_assoc,act,map_mul]

end
end ACSP.Balls
