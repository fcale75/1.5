import ACSP.OddWeil
import Mathlib.Topology.LocalAtTarget

/-!
# Local action on the characters of a fixed level outside one place

The inverse image of H acts on L by conjugation. Its kernel over H
acts by inner automorphisms of L, so the action on characters descends
to H. No splitting of the arithmetic projection is needed.
-/
namespace ACSP.OddTower
open Kernel
noncomputable section
variable {E A G k : Type} [Group E] [Group A] [Group G] [Field k]
    {p : E →* A} {U H : Subgroup A}

@[instance_reducible] def conj (p : E →* A) (c : ∀ h ∈ H, ∀ u ∈ U, Commute h u) :
    MulDistribMulAction (H.comap p) (U.comap p) where
  smul g x := ⟨g.val*x.val*g.val⁻¹,by
    rw [Subgroup.mem_comap,map_mul,map_mul,map_inv,(c _ g.property _ x.property).eq,
      mul_assoc,mul_inv_cancel,mul_one]
    exact x.property⟩
  one_smul x := by apply Subtype.ext; change 1*x.val*(1:E)⁻¹ = x.val; simp
  mul_smul g h x := by
    apply Subtype.ext
    change g.val*h.val*x.val*(g.val*h.val)⁻¹ = g.val*(h.val*x.val*h.val⁻¹)*g.val⁻¹
    group
  smul_mul g x y := by
    apply Subtype.ext
    change g.val*(x.val*y.val)*g.val⁻¹ = (g.val*x.val*g.val⁻¹)*(g.val*y.val*g.val⁻¹)
    group
  smul_one g := by apply Subtype.ext; change g.val*1*g.val⁻¹ = 1; simp

def liftMap (p : E →* A) (H : Subgroup A) : H.comap p →* H :=
  (p.comp (H.comap p).subtype).codRestrict H fun y => y.property

theorem lift_onto (onto : Function.Surjective p) (H : Subgroup A) :
    Function.Surjective (liftMap p H) := by
  rintro ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := onto y
  exact ⟨⟨x,hy⟩,rfl⟩

theorem inner (p : E →* A) (c : ∀ h ∈ H, ∀ u ∈ U, Commute h u) :
    let _ := conj p c
    Inner (U.comap p) (liftMap p H) := by
  intro _ a ha
  have e : p a.val = 1 := congrArg Subtype.val ha
  exact ⟨⟨a.val,Subgroup.mem_comap.mpr (e.symm ▸ U.one_mem)⟩,fun y => Subtype.ext rfl⟩

variable [TopologicalSpace E] [IsTopologicalGroup E]

theorem cont_conj (p : E →* A) (c : ∀ h ∈ H, ∀ u ∈ U, Commute h u) :
    let _ := conj p c
    ContinuousSMul (H.comap p) (U.comap p) := by
  intro _
  constructor
  apply Continuous.subtype_mk
  exact ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)).mul (continuous_subtype_val.comp continuous_fst).inv

def act (k : Type) [Field k] (onto : Function.Surjective p)
    (c : ∀ h ∈ H, ∀ u ∈ U, Commute h u) :
    H →* V (U.comap p) k ≃ₗ[k] V (U.comap p) k :=
  let _ := conj p c
  let _ := cont_conj p c
  adelicV k (lift_onto onto H) (inner p c)

theorem act_eval (onto : Function.Surjective p) (c : ∀ h ∈ H, ∀ u ∈ U, Commute h u)
    (g : E) (hg : p g ∈ H) (f : V (U.comap p) k) (x : U.comap p) :
    (act k onto c ⟨p g,hg⟩ f).val x = f.val (move p c g hg x) := by
  let _ := conj p c
  let _ := cont_conj p c
  have eq : act k onto c ⟨p g,hg⟩ = onV (H.comap p) (U.comap p) k ⟨g,hg⟩ :=
    adelicV_apply k (lift_onto onto H) (inner p c) ⟨g,hg⟩
  rw [eq,onV_apply]
  apply congrArg
  apply Subtype.ext
  change g⁻¹*x.val*(g⁻¹)⁻¹ = g⁻¹*x.val*g
  rw [inv_inv]

theorem smooth [TopologicalSpace A] [CompactSpace (U.comap p)]
    (onto : Function.Surjective p) (op : IsOpenMap p) (c : ∀ h ∈ H, ∀ u ∈ U, Commute h u)
    (f : V (U.comap p) k) : IsLocallyConstant (fun g => act k onto c g f) := by
  let _ := conj p c
  let _ := cont_conj p c
  have openLift : IsOpenMap (liftMap p H) := op.restrictPreimage (H : Set A)
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro y
  have eq : (fun a => act k onto c a f) ⁻¹' {y} =
      liftMap p H '' {g : H.comap p | onV (H.comap p) (U.comap p) k g f = y} := by
    ext a
    obtain ⟨g,rfl⟩ := lift_onto onto H a
    constructor
    · intro h
      exact ⟨g,by simpa only [Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_singleton_iff,act,adelicV_apply] using h,rfl⟩
    · rintro ⟨b,hb,eq⟩
      change act k onto c (liftMap p H g) f = y
      rw [← eq]
      simp only [act,adelicV_apply]
      exact hb
  rw [eq]
  exact openLift _ ((smooth_V (E := H.comap p) f).isOpen_fiber y)

theorem Compatible.equiv_act {Y : Type} [AddCommGroup Y] [Module k Y] {j : G →* A}
    {ω : G →* Y ≃ₗ[k] Y} {T : Y →ₗ[k] V (U.comap p) k} (h : Compatible j ω T)
    (onto : Function.Surjective p) (a : G) (y : Y) :
    T (ω a y) = act k onto h.commute (j.rangeRestrict a) (T y) := by
  obtain ⟨g,e⟩ := onto (j a)
  apply Subtype.ext
  funext x
  have hg : p g ∈ j.range := ⟨a,e.symm⟩
  rw [show j.rangeRestrict a = (⟨p g,hg⟩ : j.range) from Subtype.ext e.symm,
    act_eval]
  exact h.equiv a g e y x

end
end ACSP.OddTower
