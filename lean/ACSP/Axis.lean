import ACSP.OddDivision
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Constructions.SumProd

/-!
# A one-variable subspace of the three-variable Weil constituent

For the odd division-place case one may insert f(x)h(y,z) directly.
Choose an even compactly supported h which vanishes at (0,0) and takes
the value one somewhere. Neither tensor-product surjectivity nor an
extra application of 1+[-I] is needed for this part of Proposition 4.10.
-/
namespace ACSP.Axis
open scoped Pointwise

variable (k : Type*) [Field k] (P : Type*) [TopologicalSpace P] [AddCommGroup P]

private lemma closed_support {X : Type*} [TopologicalSpace X] {f : X → k}
    (h : IsLocallyConstant f) : IsClosed (Function.support f) :=
  (h.isOpen_fiber 0).isClosed_compl

/-- With vanish = true take the even functions vanishing at zero.
Otherwise take all even functions. -/
def space (vanish : Bool) : Submodule k (P → k) where
  carrier := {f | IsLocallyConstant f ∧ IsCompact (Function.support f) ∧
                (∀ x, f (-x) = f x) ∧ (vanish = true → f 0 = 0)}
  zero_mem' := ⟨IsLocallyConstant.const 0,by simp,by simp,by simp⟩
  add_mem' := by
    rintro f g ⟨a,b,c,d⟩ ⟨e,h,i,j⟩
    exact ⟨a.add e,(b.union h).of_isClosed_subset (closed_support k (a.add e))
      (Function.support_add f g),fun x => by simp [c,i],fun v => by simp [d v,j v]⟩
  smul_mem' := by
    rintro r f ⟨a,b,c,d⟩
    have l : IsLocallyConstant (r • f) := a.comp (fun x => r • x)
    refine ⟨l,b.of_isClosed_subset (closed_support k l) ?_,fun x => by simp [c],
      fun v => by simp [d v]⟩
    intro x hx zero
    exact hx (by rw [Pi.smul_apply,zero,smul_zero])

abbrev EvenSpace := ↥(space k P false)
abbrev Core := ↥(space k P true)

variable {k P}

theorem product_mem {Z : Type*} [AddCommGroup Z] [TopologicalSpace Z]
    (f : EvenSpace k P) (h : Core k Z) :
    (fun t : P × Z => f.val t.1 * h.val t.2) ∈ space k (P × Z) true := by
  have lc : IsLocallyConstant (fun t : P × Z => f.val t.1 * h.val t.2) :=
    (f.property.1.comp_continuous continuous_fst).mul
      (h.property.1.comp_continuous continuous_snd)
  refine ⟨lc,(f.property.2.1.prod h.property.2.1).of_isClosed_subset
    (closed_support k lc) ?_, ?_, ?_⟩
  · intro a ha
    exact ⟨left_ne_zero_of_mul ha, right_ne_zero_of_mul ha⟩
  · intro a
    exact congrArg₂ (· * ·) (f.property.2.2.1 a.1) (h.property.2.2.1 a.2)
  · intro _
    change f.val 0 * h.val 0 = 0
    rw [h.property.2.2.2 rfl, mul_zero]

variable {Z : Type*} [AddCommGroup Z] [TopologicalSpace Z]

def insertAxis (h : Core k Z) : EvenSpace k P →ₗ[k] Core k (P × Z) where
  toFun f := ⟨_,product_mem f h⟩
  map_add' := by
    intro f g
    apply Subtype.ext
    funext t
    exact add_mul (f.val t.1) (g.val t.1) (h.val t.2)
  map_smul' := by
    intro a f
    apply Subtype.ext
    funext t
    exact mul_assoc a (f.val t.1) (h.val t.2)

theorem insert_injective {h : Core k Z} {z : Z} (one : h.val z = 1) :
    Function.Injective (insertAxis (P := P) h) := by
  intro f g eq
  apply Subtype.ext
  funext x
  have e : f.val x * h.val z = g.val x * h.val z :=
    congrArg (fun v : Core k (P × Z) => v.val (x,z)) eq
  simpa only [one,mul_one] using e

variable [LocallyCompactSpace Z] [T2Space Z] [TotallyDisconnectedSpace Z] [ContinuousNeg Z]

/-- Use a union of compact open neighborhoods to avoid cancellation on an overlap. -/
theorem bump (k : Type*) [Field k] (z : Z) (nz : z ≠ 0) :
    ∃ h : Core k Z, h.val z = 1 := by
  classical
  obtain ⟨K,hK,intK,sub⟩ := exists_compact_subset (isOpen_compl_singleton (x := (0 : Z)))
    (show z ∈ ({0}ᶜ : Set Z) from nz)
  obtain ⟨U,cl,mem,inside⟩ :=
    loc_compact_Haus_tot_disc_of_zero_dim.exists_subset_of_mem_open intK isOpen_interior
  change IsClopen U at cl
  have cU := hK.of_isClosed_subset cl.1 (inside.trans interior_subset)
  let A := U ∪ -U
  have clA : IsClopen A := cl.union ⟨cl.1.neg,cl.2.neg⟩
  have out : (0 : Z) ∉ A := by
    have no : (0 : Z) ∉ U := fun h => sub (interior_subset (inside h)) rfl
    simp [A,no]
  let h := (LocallyConstant.const Z (1 : k)).indicator clA
  have off (x : Z) (hx : x ∉ A) : h x = 0 := LocallyConstant.indicator_of_notMem _ _ hx
  have on (x : Z) (hx : x ∈ A) : h x = 1 := LocallyConstant.indicator_of_mem _ _ hx
  refine ⟨⟨h, h.isLocallyConstant, ?_, ?_, fun _ => off 0 out⟩, on z (.inl mem)⟩
  · exact (cU.union cU.neg).of_isClosed_subset (closed_support k h.isLocallyConstant)
      (fun x hx => by_contra fun hn => hx (off x hn))
  · intro x
    have inv : -x ∈ A ↔ x ∈ A := by simp [A,or_comm]
    by_cases hx : x ∈ A
    · exact (on _ (inv.mpr hx)).trans (on _ hx).symm
    exact (off _ (mt inv.mp hx)).trans (off _ hx).symm

/-- Restriction of the local action to the first symplectic plane is the
one-variable action on each even slice. The functions in the core need not
be even in the first variable if the other coordinates are held fixed. -/
def Slice {S G : Type*} [Group S] [Group G] (a : S →* G)
    (ω : S →* EvenSpace k P ≃ₗ[k] EvenSpace k P)
    (π : G →* Core k (P × Z) ≃ₗ[k] Core k (P × Z)) : Prop :=
  ∀ (g : S) (f : Core k (P × Z)) (z : Z) (y : EvenSpace k P),
    (∀ t, f.val (t,z) = y.val t) → ∀ t, (π (a g) f).val (t,z) = (ω g y).val t

omit [LocallyCompactSpace Z] [T2Space Z] [TotallyDisconnectedSpace Z] [ContinuousNeg Z] in
theorem on_axis {S G : Type*} [Group S] [Group G] {a : S →* G}
    {ω : S →* EvenSpace k P ≃ₗ[k] EvenSpace k P}
    {π : G →* Core k (P × Z) ≃ₗ[k] Core k (P × Z)}
    (slice : Slice a ω π) (h : Core k Z) (g : S) (y : EvenSpace k P) :
    insertAxis h (ω g y) = π (a g) (insertAxis h y) := by
  apply Subtype.ext
  funext t
  have val (x : P) : (insertAxis h y).val (x,t.2) = (h.val t.2 • y : EvenSpace k P).val x :=
    mul_comm _ _
  have e := slice g _ t.2 _ val t.1
  rw [map_smul] at e
  exact (mul_comm _ _).trans e.symm

variable [LocallyCompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    [ContinuousNeg P] [Nontrivial P] [Nontrivial Z]

/-- A single copy of a local constituent per nonzero submodule gives the
precise unary subspace condition used in the division argument. -/
theorem from_local_constituents {S G T I X : Type*}
    [Group S] [Group G] [Group T] [AddCommGroup X] [Module k X]
    (ρ : G →* X ≃ₗ[k] X) (τ : T →* X ≃ₗ[k] X) (i : S →* T) (a : S →* G)
    (agree : ∀ g, ρ (a g) = τ (i g))
    (ω : I → S →* EvenSpace k P ≃ₗ[k] EvenSpace k P)
    (π : I → G →* Core k (P × Z) ≃ₗ[k] Core k (P × Z))
    (slice : ∀ c, Slice a (ω c) (π c))
    (copies : ∀ W : Submodule k X, W ≠ ⊥ → (∀ g x, x ∈ W → ρ g x ∈ W) →
      ∃ c, ∃ j : Core k (P × Z) →ₗ[k] X, Function.Injective j ∧
        (∀ g f, j (π c g f) = ρ g (j f)) ∧ ∀ f, j f ∈ W) :
    OddDivision.ContainsUnary ρ τ i ω := by
  intro W ne stable
  obtain ⟨c,j,inj,equiv,mem⟩ := copies W ne stable
  obtain ⟨z,hz⟩ := exists_ne (0 : Z)
  obtain ⟨h,one⟩ := bump k z hz
  refine ⟨c, j.comp (insertAxis h), ?_, fun y => mem _, ?_⟩
  · intro g y
    rw [LinearMap.comp_apply, on_axis (slice c), equiv, agree]
    rfl
  · obtain ⟨p,hp⟩ := exists_ne (0 : P)
    obtain ⟨f,hf⟩ := bump k p hp
    let y : EvenSpace k P := ⟨f.val,f.property.1,f.property.2.1,f.property.2.2.1,by simp⟩
    refine ⟨y,?_⟩
    intro zero
    have H : Function.Injective (j.comp (insertAxis (P := P) h)) :=
      inj.comp (insert_injective one)
    have y0 := H (zero.trans (map_zero _).symm)
    have e : f.val p = 0 := congrArg (fun v : EvenSpace k P => v.val p) y0
    exact one_ne_zero (hf.symm.trans e)

end ACSP.Axis
