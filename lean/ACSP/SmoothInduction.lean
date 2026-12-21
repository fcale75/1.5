import ACSP.SmoothAdelic
import ACSP.PrincipalSchur

/-! # The smooth principal series and its admissibility

Evaluation on a set of representatives of the image of K in G/J
determines a J-fixed function. The image is finite for any open J.
-/
namespace ACSP.Picard.Principal
open ClassSet Weil Topology
noncomputable section
variable {G k V T : Type} [Group G] [Field k] [CommGroup T] [TopologicalSpace G]
    (U : Subgroup G) (τ : T →* G) (χ : T →* kˣ)

def space : Submodule k (G → k) where
  carrier := {f | IsLocallyConstant (fun g => ClassSet.regular G k g f) ∧
    ∀ u ∈ U, ∀ t g, f (u * τ t * g) = (χ t).val * f g}
  zero_mem' := ⟨by simp only [map_zero]; exact IsLocallyConstant.const _,by simp⟩
  add_mem' := by
    intro f h hf hh
    refine ⟨?_,fun u hu t g => ?_⟩
    · simp only [map_add]
      exact hf.1.add hh.1
    · simp only [Pi.add_apply,hf.2 u hu t g,hh.2 u hu t g,mul_add]
  smul_mem' := by
    intro a f hf
    refine ⟨?_,fun u hu t g => ?_⟩
    · simp only [map_smul]
      exact hf.1.comp (fun v => a • v)
    · simp only [Pi.smul_apply,hf.2 u hu t g,smul_eq_mul,mul_left_comm]

variable [IsTopologicalGroup G]

theorem stable : Stable (ClassSet.regular G k) (space U τ χ) := by
  intro a f hf
  refine ⟨?_,?_⟩
  · simp only [← LinearEquiv.mul_apply,← map_mul]
    exact hf.1.comp_continuous (continuous_id.mul continuous_const)
  intro u hu t g
  change f (u * τ t * g * a) = _ * f (g*a)
  rw [mul_assoc,hf.2 u hu]

def series : G →* space U τ χ ≃ₗ[k] space U τ χ :=
  Shear.restrict (ClassSet.regular G k) _ (stable U τ χ)

theorem smooth : Smooth (series U τ χ) := by
  intro f
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  filter_upwards [f.property.1.eventually_eq a] with b hb
  exact Subtype.ext hb

theorem admissible {K : Set G} (cp : IsCompact K) (iw : Iwasawa U τ K) :
    Admissible (series U τ χ) := by
  intro J _
  let _ := isCompact_iff_compactSpace.mp cp
  let _ : DiscreteTopology (G ⧸ J.toSubgroup) := QuotientGroup.discreteTopology J.isOpen
  let b : K → G ⧸ J.toSubgroup := fun g => g.val
  have lc : IsLocallyConstant b := (IsLocallyConstant.iff_continuous b).mpr
    (QuotientGroup.continuous_mk.comp continuous_subtype_val)
  let _ := lc.range_finite.fintype
  let r := fun y : Set.range b => y.property.choose
  let W := ClassSet.fixedSpace (series U τ χ) J.toSubgroup
  let ev : W →ₗ[k] (Set.range b → k) :=
    { toFun := fun v y => v.val.val (r y).val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective (V₂ := Set.range b → k) ev ?_
  intro v w eqv
  apply Subtype.ext
  apply Subtype.ext
  funext g
  obtain ⟨u,hu,t,h,hh,rfl⟩ := iw g
  let y : Set.range b := ⟨b ⟨h,hh⟩,⟨⟨h,hh⟩,rfl⟩⟩
  have eq : (⟦(r y).val⟧ : G ⧸ J.toSubgroup) = ⟦h⟧ := y.property.choose_spec
  have mem := QuotientGroup.eq.mp eq
  have fix (z : W) : z.val.val h = z.val.val (r y).val := by
    have e := congrFun (congrArg Subtype.val (z.property _ mem)) (r y).val
    change z.val.val ((r y).val * ((r y).val⁻¹ * h)) = z.val.val (r y).val at e
    rwa [mul_inv_cancel_left] at e
  have z : v.val.val (r y).val = w.val.val (r y).val := congrFun eqv y
  change v.val.val (u * τ t * h) = w.val.val (u * τ t * h)
  rw [v.val.property.2 u hu,w.val.property.2 u hu,fix v,fix w,z]

variable [AddCommGroup V] [Module k V] (σ : G →* V ≃ₗ[k] V)

def Embeds : Prop :=
  ∃ f : V →ₗ[k] space U τ χ, Function.Injective f ∧
    ∀ g v, f (σ g v) = series U τ χ g (f v)

theorem Embeds.admissible {K : Set G} {U : Subgroup G} {τ : T →* G} {χ : T →* kˣ}
    {σ : G →* V ≃ₗ[k] V} (e : Embeds U τ χ σ) (cp : IsCompact K) (iw : Iwasawa U τ K) :
    Admissible σ := by
  obtain ⟨f,inj,eq⟩ := e
  intro J compact
  have := Principal.admissible U τ χ cp iw J compact
  let F := (f.comp (ClassSet.fixedSpace σ J.toSubgroup).subtype).codRestrict
    (ClassSet.fixedSpace (series U τ χ) J.toSubgroup) (by
      intro v g hg
      change series U τ χ g (f v.val) = f v.val
      rw [← eq,v.property _ hg])
  refine FiniteDimensional.of_injective (V₂ := ↥(ClassSet.fixedSpace (series U τ χ) J.toSubgroup)) F ?_
  intro x y h
  exact Subtype.ext (inj (congrArg Subtype.val h))

variable [TopologicalSpace T] {U τ σ}

theorem embeds {K : Set G} (sm : Smooth σ) {x : V} (A : Induced σ U τ K x) :
    Embeds U τ A.χ σ := by
  have mem (v) : A.f v ∈ space U τ A.χ := by
    refine ⟨?_,fun u hu t g => ?_⟩
    · have e : (fun g => ClassSet.regular G k g (A.f v)) = A.f ∘ (fun g => σ g v) := by
        funext g h
        exact (A.equiv v g h).symm
      rw [e]
      exact (sm v).comp A.f
    · rw [mul_assoc,A.unip _ hu,A.torus]
  refine ⟨A.f.codRestrict _ mem,fun _ _ h => A.inj (congrArg Subtype.val h),?_⟩
  intro g v
  exact Subtype.ext (funext fun h => A.equiv v g h)

end
end ACSP.Picard.Principal
