import ACSP.CharacterSpace
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Characters at congruence levels inside a profinite completion

Here E is the profinite completion at one initial level and A its
congruence quotient. Every continuous character of ker p extends to the
inverse image of an open subgroup of A. A character at such a level
dies on the kernel precisely when it dies upon further restriction.
-/
namespace ACSP.Levels
open Kernel

variable {E A k : Type*} [Group E] [Group A] [TopologicalSpace E] [TopologicalSpace A]
    [Field k] {p : E →* A}

abbrev pre (p : E →* A) (U : OpenSubgroup A) := U.toSubgroup.comap p

omit [TopologicalSpace E] in
theorem ker_le (p : E →* A) (U : OpenSubgroup A) : p.ker ≤ pre p U := by
  intro x hx
  change p x ∈ U
  rw [MonoidHom.mem_ker.mp hx]
  exact U.one_mem

def restrict {H K : Subgroup E} (le : H ≤ K) : V K k →ₗ[k] V H k where
  toFun f := ⟨f.val ∘ Subgroup.inclusion le,fun x y => by
    simp only [Function.comp_apply,map_mul,f.property.1],
    f.property.2.comp_continuous (continuous_subtype_val.subtype_mk _)⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def asHom {H : Subgroup E} (f : V H k) : H →* Multiplicative k where
  toFun x := .ofAdd (f.val x)
  map_mul' x y := congrArg Multiplicative.ofAdd (f.property.1 x y)
  map_one' := congrArg Multiplicative.ofAdd (at_one f)

variable [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E]

/-- Find one open normal subgroup of E whose intersection with H is
in the kernel of the given character of H. -/
theorem choose_normal {H : Subgroup E} (f : V H k) :
    ∃ N : OpenNormalSubgroup E, ∀ x : H, x.val ∈ N → f.val x = 0 := by
  obtain ⟨U,op,eq⟩ := isOpen_induced_iff.mp (f.property.2.isOpen_fiber 0)
  have one : 1 ∈ U := by
    change (1 : H) ∈ Subtype.val ⁻¹' U
    rw [eq]
    exact at_one f
  obtain ⟨N,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one op one
  refine ⟨N,fun x hx => ?_⟩
  have h : x ∈ Subtype.val ⁻¹' U := sub hx
  rw [eq] at h
  exact h

def imageLevel (op : IsOpenMap p) (N : OpenNormalSubgroup E) : OpenSubgroup A :=
  ⟨N.toOpenSubgroup.toSubgroup.map p,op _ N.toOpenSubgroup.isOpen⟩

/-- Descend first to the image of the kernel in E/N, then pull back
along the inverse image of p(N). -/
theorem extend (op : IsOpenMap p) (f : V p.ker k) :
    ∃ (U : OpenSubgroup A) (F : V (pre p U) k), restrict (ker_le p U) F = f := by
  obtain ⟨N,kill⟩ := choose_normal f
  let M := N.toOpenSubgroup.toSubgroup
  have norm : M.Normal := N.isNormal'
  let U := imageLevel op N
  let π := QuotientGroup.mk' M
  let a := π.comp p.ker.subtype
  have ker : a.rangeRestrict.ker ≤ (asHom f).ker := by
    intro x hx
    have eq : π x.val = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    exact MonoidHom.mem_ker.mpr (congrArg Multiplicative.ofAdd
      (kill x ((QuotientGroup.eq_one_iff _).mp eq)))
  let b := a.rangeRestrict.liftOfSurjective a.rangeRestrict_surjective ⟨asHom f,ker⟩
  have on_ker (x : p.ker) : b (a.rangeRestrict x) = asHom f x :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨_,ker⟩ _
  have mem (x : pre p U) : π x.val ∈ a.range := by
    obtain ⟨n,hn,h⟩ := x.property
    have hker : x.val*n⁻¹ ∈ p.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,h,mul_inv_cancel]
    refine ⟨⟨_,hker⟩,?_⟩
    change π (x.val*n⁻¹) = π x.val
    have en : π n = 1 := (QuotientGroup.eq_one_iff _).mpr hn
    rw [map_mul,map_inv,en,inv_one,mul_one]
  let j := (π.comp (pre p U).subtype).codRestrict a.range mem
  have cd : Continuous j := (QuotientGroup.continuous_mk.comp
    (continuous_subtype_val : Continuous (fun x : pre p U => x.val))).subtype_mk mem
  have : DiscreteTopology (E ⧸ M) := QuotientGroup.discreteTopology N.toOpenSubgroup.isOpen
  let F : V (pre p U) k := ⟨fun x => (b (j x)).toAdd,fun x y => by
    simp only [map_mul,toAdd_mul],
    (IsLocallyConstant.of_discrete (fun z => (b z).toAdd)).comp_continuous cd⟩
  refine ⟨U,F,Subtype.ext ?_⟩
  funext x
  exact congrArg Multiplicative.toAdd (on_ker x)

/-- A character lost on the congruence kernel is already lost at an
open congruence level, even for coefficients in an infinite field. -/
theorem eventually_zero (op : IsOpenMap p) {U : OpenSubgroup A} (f : V (pre p U) k) :
    restrict (ker_le p U) f = 0 ↔
      ∃ (W : OpenSubgroup A) (le : W ≤ U),
        restrict (Subgroup.comap_mono (f := p) (show W.toSubgroup ≤ U.toSubgroup from le)) f = 0 := by
  constructor
  · intro trivial
    obtain ⟨N,kill⟩ := choose_normal f
    let W := imageLevel op N ⊓ U
    have le : W ≤ U := inf_le_right
    refine ⟨W,le,Subtype.ext ?_⟩
    funext x
    have hx : p x.val ∈ W := x.property
    obtain ⟨n,hn,eq⟩ := (show p x.val ∈ imageLevel op N from hx.1)
    have nk : n ∈ pre p U := by
      change p n ∈ U
      rw [eq]
      exact le hx
    let a : pre p U := ⟨n,nk⟩
    let b := Subgroup.inclusion (Subgroup.comap_mono (f := p)
      (show W.toSubgroup ≤ U.toSubgroup from le)) x
    have diff : x.val*n⁻¹ ∈ p.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,eq,mul_inv_cancel]
    have zero : f.val (b*a⁻¹) = 0 := congrArg (fun z : V p.ker k => z.val ⟨_,diff⟩) trivial
    rw [f.property.1,at_inv,kill a hn,neg_zero,add_zero] at zero
    exact zero
  · rintro ⟨W,le,zero⟩
    apply Subtype.ext
    funext x
    exact congrArg (fun v : V (pre p W) k => v.val (Subgroup.inclusion (ker_le p W) x)) zero

/-- Equality in the limit can be tested on the kernel. -/
theorem eventually_equal (op : IsOpenMap p) {U U' : OpenSubgroup A}
    (f : V (pre p U) k) (g : V (pre p U') k) :
    restrict (ker_le p U) f = restrict (ker_le p U') g ↔
      ∃ (W : OpenSubgroup A) (l : pre p W ≤ pre p U) (r : pre p W ≤ pre p U'),
        restrict l f = restrict r g := by
  constructor
  · intro eq
    let B := U ⊓ U'
    have l : pre p B ≤ pre p U := Subgroup.comap_mono inf_le_left
    have r : pre p B ≤ pre p U' := Subgroup.comap_mono inf_le_right
    have h : restrict (ker_le p B) (restrict l f - restrict r g) = 0 := by
      rw [map_sub,sub_eq_zero]
      exact eq
    obtain ⟨W,le,zero⟩ := (eventually_zero op _).mp h
    have s : pre p W ≤ pre p B := Subgroup.comap_mono le
    rw [map_sub,sub_eq_zero] at zero
    exact ⟨W,s.trans l,s.trans r,zero⟩
  · rintro ⟨W,l,r,eq⟩
    apply Subtype.ext
    funext x
    exact congrArg (fun v : V (pre p W) k => v.val (Subgroup.inclusion (ker_le p W) x)) eq

end ACSP.Levels
