import ACSP.AbelianQuotient
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The spaces in Proposition 3.1

Write V for the continuous additive characters of C with values in a
discrete field k and X for their quotient by the invariant characters.
E is the arithmetic completion, acting on C by conjugation.
-/

namespace ACSP.Kernel
open Topology

variable {C k E : Type*} [Group C] [TopologicalSpace C] [Field k] [Group E]

def characters (C k : Type*) [Group C] [TopologicalSpace C] [Field k] :
    Submodule k (C → k) where
  carrier := {f | (∀ x y, f (x*y) = f x + f y) ∧ IsLocallyConstant f}
  zero_mem' := ⟨by simp, IsLocallyConstant.const _⟩
  add_mem' := by
    rintro f g ⟨hf,lf⟩ ⟨hg,lg⟩
    exact ⟨fun x y => by simp [hf,hg,add_add_add_comm],lf.add lg⟩
  smul_mem' := by
    rintro r f ⟨h,l⟩
    exact ⟨fun x y => by simp [h,mul_add],l.comp (fun x => r • x)⟩

abbrev V (C k : Type*) [Group C] [TopologicalSpace C] [Field k] := ↥(characters C k)

theorem at_one (f : V C k) : f.val 1 = 0 := by
  have h := f.property.1 1 1
  simpa using h

theorem at_inv (f : V C k) (x : C) : f.val x⁻¹ = - f.val x := by
  rw [eq_neg_iff_add_eq_zero,← f.property.1,inv_mul_cancel,at_one]

theorem at_conj (f : V C k) (a x : C) : f.val (a*x*a⁻¹) = f.val x := by
  rw [f.property.1,f.property.1,at_inv]
  abel

variable [MulDistribMulAction E C] [ContinuousConstSMul E C]

def pull (g : E) (f : V C k) : V C k :=
  ⟨fun c => f.val (g⁻¹ • c), fun c d => by simp only [smul_mul',f.property.1],
    f.property.2.comp_continuous (continuous_const_smul g⁻¹)⟩

def onV (E C k : Type*) [Group C] [TopologicalSpace C] [Field k] [Group E]
    [MulDistribMulAction E C] [ContinuousConstSMul E C] :
    E →* V C k ≃ₗ[k] V C k where
  toFun g := {
    toFun := pull g
    invFun := pull g⁻¹
    left_inv := by intro f; apply Subtype.ext; funext x; simp [pull]
    right_inv := by intro f; apply Subtype.ext; funext x; simp [pull]
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  map_one' := by
    apply LinearEquiv.ext
    intro f
    apply Subtype.ext
    funext x
    change f.val ((1 : E)⁻¹ • x) = f.val x
    simp
  map_mul' := by
    intro g h
    apply LinearEquiv.ext
    intro f
    apply Subtype.ext
    funext x
    change f.val ((g*h)⁻¹ • x) = f.val (h⁻¹ • g⁻¹ • x)
    rw [mul_inv_rev,mul_smul]

theorem onV_apply (g : E) (f : V C k) (c : C) :
    (onV E C k g f).val c = f.val (g⁻¹ • c) := rfl

def invariants (E C k : Type*) [Group C] [TopologicalSpace C] [Field k] [Group E]
    [MulDistribMulAction E C] [ContinuousConstSMul E C] : Submodule k (V C k) where
  carrier := {f | ∀ g : E, onV E C k g f = f}
  zero_mem' := fun _ => map_zero _
  add_mem' := by intro x y h h' g; rw [map_add,h g,h' g]
  smul_mem' := by intro a x h g; rw [map_smul,h g]

abbrev X (E C k : Type*) [Group C] [TopologicalSpace C] [Field k] [Group E]
    [MulDistribMulAction E C] [ContinuousConstSMul E C] := V C k ⧸ invariants E C k

def onQuotient (g : E) : X E C k →ₗ[k] X E C k :=
  (invariants E C k).mapQ _ (onV E C k g).toLinearMap
    (by intro f h; change onV E C k g f ∈ invariants E C k; rw [h g]; exact h)

theorem quotient_apply (g : E) (f : V C k) :
    onQuotient (C := C) (k := k) g ((invariants E C k).mkQ f) =
      (invariants E C k).mkQ (onV E C k g f) := rfl

theorem quotient_one (x : X E C k) : onQuotient (C := C) (k := k) (1 : E) x = x := by
  obtain ⟨f,rfl⟩ := (invariants E C k).mkQ_surjective x
  rw [quotient_apply,map_one (onV E C k)]
  rfl

theorem quotient_mul (g h : E) (x : X E C k) :
    onQuotient (C := C) (k := k) (g*h) x = onQuotient (C := C) (k := k) g (onQuotient (C := C) (k := k) h x) := by
  obtain ⟨f,rfl⟩ := (invariants E C k).mkQ_surjective x
  rw [quotient_apply,quotient_apply,quotient_apply,map_mul,LinearEquiv.mul_apply]

def onX (E C k : Type*) [Group C] [TopologicalSpace C] [Field k] [Group E]
    [MulDistribMulAction E C] [ContinuousConstSMul E C] :
    E →* X E C k ≃ₗ[k] X E C k where
  toFun g := LinearEquiv.ofLinearMap (onQuotient (C := C) (k := k) g) (onQuotient (C := C) (k := k) g⁻¹)
    (by apply LinearMap.ext; intro x; rw [LinearMap.comp_apply,← quotient_mul,mul_inv_cancel,quotient_one]; rfl)
    (by apply LinearMap.ext; intro x; rw [LinearMap.comp_apply,← quotient_mul,inv_mul_cancel,quotient_one]; rfl)
  map_one' := LinearEquiv.ext quotient_one
  map_mul' g h := LinearEquiv.ext (quotient_mul g h)

theorem onX_apply (g : E) (f : V C k) :
    onX E C k g ((invariants E C k).mkQ f) =
      (invariants E C k).mkQ (onV E C k g f) := rfl

variable {A : Type*} [Group A]

/-- Conjugation by the kernel disappears on characters. -/
def Inner (C : Type*) [Group C] [MulDistribMulAction E C] (p : E →* A) : Prop :=
  ∀ g, p g = 1 → ∃ a : C, ∀ x : C, g • x = a*x*a⁻¹

theorem kernel_onV {p : E →* A} (h : Inner C p) (k : Type*) [Field k] :
    p.ker ≤ (onV E C k).ker := by
  intro g hg
  obtain ⟨a,ha⟩ := h g⁻¹ (by rw [map_inv,MonoidHom.mem_ker.mp hg,inv_one])
  apply MonoidHom.mem_ker.mpr
  apply LinearEquiv.ext
  intro f
  apply Subtype.ext
  funext x
  rw [onV_apply,ha,at_conj]
  rfl

theorem kernel_onX {p : E →* A} (h : Inner C p) (k : Type*) [Field k] :
    p.ker ≤ (onX E C k).ker := by
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply LinearEquiv.ext
  intro x
  obtain ⟨f,rfl⟩ := (invariants E C k).mkQ_surjective x
  rw [onX_apply,MonoidHom.mem_ker.mp (kernel_onV h k hg)]
  rfl

noncomputable def adelic (k : Type*) [Field k] {p : E →* A}
    (onto : Function.Surjective p) (h : Inner C p) : A →* X E C k ≃ₗ[k] X E C k :=
  p.liftOfSurjective onto ⟨_,kernel_onX h k⟩

theorem adelic_apply (k : Type*) [Field k] {p : E →* A}
    (onto : Function.Surjective p) (h : Inner C p) (g : E) :
    adelic k onto h (p g) = onX E C k g :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨_,kernel_onX h k⟩ _

section Smooth
variable [CompactSpace C] [TopologicalSpace E] [IsTopologicalGroup E] [ContinuousSMul E C]

theorem smooth_V (f : V C k) : IsLocallyConstant (fun g => onV E C k g f) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  let d := fun z : E × C => f.val (z.1⁻¹ • z.2) - f.val (g⁻¹ • z.2)
  have lc : IsLocallyConstant d :=
    (f.property.2.comp_continuous (continuous_fst.inv.smul continuous_snd)).sub
      (f.property.2.comp_continuous (continuous_const.smul continuous_snd))
  have in0 : ({g} : Set E) ×ˢ (Set.univ : Set C) ⊆ {z | d z = 0} := by
    rintro ⟨a,c⟩ ⟨ha,_⟩
    obtain rfl : a = g := ha
    exact sub_self _
  obtain ⟨U,W,op,_,hg,hw,eq⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (lc.isOpen_fiber 0) in0
  apply Filter.Eventually.mono (op.eventually_mem (hg (Set.mem_singleton g)))
  intro a ha
  apply Subtype.ext
  funext x
  exact sub_eq_zero.mp (eq (show (a,x) ∈ U ×ˢ W from ⟨ha,hw (Set.mem_univ _)⟩))

theorem smooth_X (x : X E C k) : IsLocallyConstant (fun g => onX E C k g x) := by
  obtain ⟨f,rfl⟩ := (invariants E C k).mkQ_surjective x
  exact (smooth_V (E := E) f).comp (invariants E C k).mkQ

theorem smooth_adelic [TopologicalSpace A] {p : E →* A} (onto : Function.Surjective p)
    (op : IsOpenMap p) (h : Inner C p) (x : X E C k) :
    IsLocallyConstant (fun a => adelic k onto h a x) := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro y
  have e : (fun a => adelic k onto h a x) ⁻¹' {y} = p '' {g : E | onX E C k g x = y} := by
    ext a
    obtain ⟨g,rfl⟩ := onto a
    constructor
    · intro hx
      exact ⟨g,by simpa only [Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_singleton_iff,adelic_apply] using hx,rfl⟩
    · rintro ⟨b,hb,eq⟩
      change adelic k onto h (p g) x = y
      rw [← eq,adelic_apply]
      exact hb
  rw [e]
  exact op _ ((smooth_X x).isOpen_fiber y)

end Smooth
end ACSP.Kernel
