import ACSP.Essential

/-!
# The image of 1 + J in characteristic two

For the full local model J is the action of the central element -I.
Once the essential-submodule argument has been proved, this identifies
the core as a subrepresentation and gives the triviality of the even
quotient without computing a Fourier integral.
-/
namespace ACSP.Weil
open Axis Generation Filter Topology

variable {k P X G Y : Type*} [Field k] [Field P] [AddCommGroup X] [Module P X]
  [TopologicalSpace X] [Group G] [AddCommGroup Y] [Module k Y]

def Stable (ω : G →* Y ≃ₗ[k] Y) (W : Submodule k Y) : Prop :=
  ∀ g y, y ∈ W → ω g y ∈ W

/-- Properties of the full Schrödinger model used here. The shear
condition expresses separation of two points by one upper shear. -/
structure Model (P X : Type*) [Field P] [AddCommGroup X] [Module P X]
    [TopologicalSpace X] (ω : G →* Y ≃ₗ[k] Y) where
  val : Y →ₗ[k] X → k
  inj : Function.Injective val
  lc : ∀ y, IsLocallyConstant (val y)
  cp : ∀ y, IsCompact (Function.support (val y))
  levi : ∀ a : X ≃ₗ[P] X, ∃ g, ∀ y, val (ω g y) = val y ∘ a
  shear : ∀ x y : X, x ≠ y → x ≠ -y →
    ∃ g, ∃ m : X → k, IsLocallyConstant m ∧ m x ≠ m y ∧ ∀ z, val (ω g z) = m * val z
  J : G
  central : ∀ g, g*J = J*g
  reflect : ∀ y x, val (ω J y) x = val y (-x)
  asymmetric : ∃ y x, val y (-x) ≠ val y x

variable {ω : G →* Y ≃ₗ[k] Y} (M : Model P X ω)
namespace Model

def difference : Y →ₗ[k] Y := (ω M.J).toLinearMap + LinearMap.id

theorem central_action (g : G) (y : Y) : ω g (ω M.J y) = ω M.J (ω g y) := by
  rw [← LinearEquiv.mul_apply,← map_mul,M.central,map_mul,LinearEquiv.mul_apply]

theorem stable_range : Stable ω M.difference.range := by
  rintro g _ ⟨z,rfl⟩
  exact ⟨ω g z,by simp [difference,M.central_action]⟩

variable [CharP k 2] [NeBot (𝓝[≠] (0 : X))]

theorem contains (W : Submodule k Y) (nz : W ≠ ⊥) (stable : Stable ω W) :
    space k X true ≤ W.map M.val := by
  apply essential (P := P)
  · obtain ⟨y,hy,ny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
    exact (Submodule.ne_bot_iff _).mpr ⟨_,⟨y,hy,rfl⟩,
      fun bad => ny (M.inj (bad.trans (map_zero _).symm))⟩
  · rintro _ ⟨y,_,rfl⟩
    exact M.lc y
  · rintro _ ⟨y,_,rfl⟩
    exact M.cp y
  · rintro a _ ⟨y,hy,rfl⟩
    obtain ⟨g,hg⟩ := M.levi a
    exact ⟨_,stable g y hy,hg y⟩
  · intro x y ne neg
    obtain ⟨g,m,lc,hm,e⟩ := M.shear x y ne neg
    refine ⟨m,⟨lc,?_⟩,hm⟩
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,stable g z hz,e z⟩

omit [NeBot (𝓝[≠] (0 : X))] in
theorem range_ne : M.difference.range ≠ ⊥ := by
  obtain ⟨y,x,h⟩ := M.asymmetric
  refine (Submodule.ne_bot_iff _).mpr ⟨_,M.difference.mem_range_self y,?_⟩
  intro e
  have a := congrArg (fun z => M.val z x) e
  simp only [difference,LinearMap.add_apply,LinearEquiv.coe_coe,LinearMap.id_apply,
    map_add,Pi.add_apply,M.reflect,map_zero,Pi.zero_apply] at a
  exact h (CharTwo.add_eq_zero.mp a)

theorem image : M.difference.range.map M.val = space k X true := by
  apply le_antisymm _ (M.contains _ M.range_ne M.stable_range)
  rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
  refine ⟨M.lc _,M.cp _,?_,?_⟩
  · intro x
    simp [difference,M.reflect,add_comm]
  · intro _
    simp [difference,M.reflect,CharTwo.add_self_eq_zero]

theorem in_range (y : Y) :
    y ∈ M.difference.range ↔ ω M.J y = y ∧ M.val y 0 = 0 := by
  constructor
  · intro hy
    have h : M.val y ∈ space k X true := M.image ▸
      (show M.val y ∈ M.difference.range.map M.val from ⟨_,hy,rfl⟩)
    exact ⟨M.inj (funext fun x => (M.reflect y x).trans (h.2.2.1 x)),h.2.2.2 rfl⟩
  · rintro ⟨a,b⟩
    have h : M.val y ∈ M.difference.range.map M.val := by
      rw [M.image]
      exact ⟨M.lc y,M.cp y,fun x => by rw [← M.reflect,a],fun _ => b⟩
    obtain ⟨z,hz,e⟩ := h
    exact M.inj e ▸ hz

theorem simple (W : Submodule k Y) (nz : W ≠ ⊥) (stable : Stable ω W)
    (sub : W ≤ M.difference.range) : W = M.difference.range := by
  apply le_antisymm sub
  intro y hy
  have mem : M.val y ∈ M.difference.range.map M.val := ⟨_,hy,rfl⟩
  rw [M.image] at mem
  obtain ⟨z,hz,e⟩ := M.contains W nz stable mem
  exact M.inj e ▸ hz

/-- Evaluation at zero on even vectors is invariant. Its kernel is exactly
the image above. A single even vector with value one gives surjectivity. -/
theorem eval_zero [Group.IsPerfect G] (b : Y) (even : ω M.J b = b) (one : M.val b 0 = 1)
    (g : G) (y : Y) (hy : ω M.J y = y) : M.val (ω g y) 0 = M.val y 0 := by
  have scale (a : G) (z : Y) (hz : ω M.J z = z) :
      M.val (ω a z) 0 = M.val z 0 * M.val (ω a b) 0 := by
    have h : z - M.val z 0 • b ∈ M.difference.range := by
      rw [M.in_range]
      exact ⟨by simp [hz,even], by simp [one]⟩
    have zero := ((M.in_range _).mp (M.stable_range a _ h)).2
    apply sub_eq_zero.mp
    simpa using zero
  let χ : G →* k := {
    toFun a := M.val (ω a b) 0
    map_one' := by simp [one]
    map_mul' := by
      intro a d
      have e : ω M.J (ω d b) = ω d b := by rw [← M.central_action,even]
      rw [map_mul, LinearEquiv.mul_apply, scale a _ e,mul_comm] }
  have trivial : χ.toHomUnits g = 1 :=
    Abelianization.commutator_subset_ker χ.toHomUnits Group.IsPerfect.mem_commutator
  have eq : M.val (ω g b) 0 = 1 := congrArg Units.val trivial
  rw [scale g y hy,eq,mul_one]

/-- Identify the range inside Y with the concrete space of functions. -/
noncomputable def identify : M.difference.range ≃ₗ[k] Core k X :=
  let f := M.val.comp M.difference.range.subtype
  let h : f.range = space k X true := by
    rw [LinearMap.range_comp,Submodule.range_subtype,M.image]
  (LinearEquiv.ofInjective f (M.inj.comp Subtype.val_injective)).trans
    (LinearEquiv.ofEq _ _ h)

theorem identify_val (y : M.difference.range) : (M.identify y).val = M.val y.val := rfl

noncomputable def embed : Core k X →ₗ[k] Y :=
  M.difference.range.subtype.comp M.identify.symm.toLinearMap

theorem embed_val (f : Core k X) : M.val (M.embed f) = f.val := by
  change M.val (M.identify.symm f).val = f.val
  rw [← M.identify_val,M.identify.apply_symm_apply]

theorem embed_injective : Function.Injective M.embed := by
  intro f h eq
  exact Subtype.ext (by rw [← M.embed_val,← M.embed_val,eq])

theorem embed_mem (W : Submodule k Y) (nz : W ≠ ⊥) (stable : Stable ω W) (f : Core k X) :
    M.embed f ∈ W := by
  obtain ⟨y,hy,e⟩ := M.contains W nz stable f.property
  exact M.inj (e.trans (M.embed_val f).symm) ▸ hy

omit [CharP k 2] [NeBot (𝓝[≠] (0 : X))] in
private theorem maps_range (g : G) :
    M.difference.range.map (ω g).toLinearMap = M.difference.range := by
  apply le_antisymm
  · rintro _ ⟨y,hy,rfl⟩
    exact M.stable_range g y hy
  · intro y hy
    exact ⟨_,M.stable_range g⁻¹ y hy,by simp⟩

noncomputable def coreEquiv (g : G) : Core k X ≃ₗ[k] Core k X :=
  M.identify.symm.trans (((ω g).ofSubmodules _ _ (M.maps_range g)).trans M.identify)

theorem coreEquiv_apply (g : G) (f : Core k X) :
    M.embed (M.coreEquiv g f) = ω g (M.embed f) := by
  simp only [coreEquiv,embed,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,Submodule.subtype_apply,
    LinearEquiv.ofSubmodules_apply]

noncomputable def coreAction : G →* Core k X ≃ₗ[k] Core k X where
  toFun := M.coreEquiv
  map_one' := by
    apply LinearEquiv.ext
    intro f
    apply M.embed_injective
    rw [M.coreEquiv_apply,map_one]
    rfl
  map_mul' := by
    intro g h
    apply LinearEquiv.ext
    intro f
    apply M.embed_injective
    rw [M.coreEquiv_apply,LinearEquiv.mul_apply,M.coreEquiv_apply,M.coreEquiv_apply,
      map_mul,LinearEquiv.mul_apply]

theorem embed_equivariant (g : G) (f : Core k X) :
    M.embed (M.coreAction g f) = ω g (M.embed f) := M.coreEquiv_apply g f

end Model
end ACSP.Weil
