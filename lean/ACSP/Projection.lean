import Mathlib.Algebra.Module.Pi
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Cutting out compact sets by locally constant multipliers

In Lemma 3.3 the upper shears distinguish points modulo sign. For a given
vector it is enough to distinguish two compact subsets of its support.
This proof works in arbitrary characteristic without a Haar measure or
a choice of lattice. It also applies to finite function spaces.
-/
namespace ACSP.Projection

variable {X k : Type*} [TopologicalSpace X] [Field k]
variable {W : Submodule k (X → k)}

/-- Multiplication by f preserves the specified subspace. -/
def Acts (W : Submodule k (X → k)) (f : X → k) : Prop :=
  IsLocallyConstant f ∧ ∀ v ∈ W, f * v ∈ W

private lemma one_acts : Acts W 1 :=
  ⟨IsLocallyConstant.const (1 : k), fun v hv => by rwa [one_mul]⟩

private lemma Acts.mul {f g : X → k} (a : Acts W f) (b : Acts W g) :
    Acts W (f * g) :=
  ⟨a.1.mul b.1, fun v hv => by rw [mul_assoc]; exact a.2 _ (b.2 v hv)⟩

private lemma Acts.compl {f : X → k} (a : Acts W f) : Acts W (1 - f) :=
  ⟨(IsLocallyConstant.const (1 : k)).sub a.1, fun v hv => by
    rw [sub_mul, one_mul]; exact W.sub_mem hv (a.2 v hv)⟩

private lemma normalized {x y : X} {f : X → k} (a : Acts W f) (ne : f x ≠ f y) :
    ∃ g, Acts W g ∧ g x = 1 ∧ g y = 0 := by
  let c := (f x - f y)⁻¹
  let g : X → k := fun t => c * (f t - f y)
  have act : Acts W g := by
    refine ⟨a.1.comp (fun b => c * (b - f y)), ?_⟩
    intro v hv
    have e : g * v = c • (f * v - (f y) • v) := by
      ext t
      simp only [Pi.mul_apply, g, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, mul_assoc, sub_mul]
    rw [e]
    exact W.smul_mem c (W.sub_mem (a.2 _ hv) (W.smul_mem _ hv))
  exact ⟨g, act, inv_mul_cancel₀ (sub_ne_zero.mpr ne), by simp [g]⟩

private lemma point {x : X} {B : Set X} (compact : IsCompact B)
    (sep : ∀ y ∈ B, ∃ f, Acts W f ∧ f x ≠ f y) :
    ∃ f, Acts W f ∧ f x = 1 ∧ ∀ y ∈ B, f y = 0 := by
  refine compact.induction_on ⟨1, one_acts, rfl, by simp⟩ ?_ ?_ ?_
  · rintro s t sub ⟨f,h,p,q⟩
    exact ⟨f,h,p,fun y hy => q y (sub hy)⟩
  · rintro s t ⟨f,h,p,q⟩ ⟨g,h',p',q'⟩
    refine ⟨f*g,h.mul h', by simp [p,p'], ?_⟩
    rintro y (hy|hy)
    · simp [q y hy]
    · simp [q' y hy]
  · intro y hy
    obtain ⟨f,h,ne⟩ := sep y hy
    obtain ⟨g,hg,u,v⟩ := normalized h ne
    exact ⟨{z | g z = 0}, mem_nhdsWithin_of_mem_nhds ((hg.1.isOpen_fiber 0).mem_nhds v),
      g,hg,u,fun _ hz => hz⟩

theorem separate {A B : Set X} (ha : IsCompact A) (hb : IsCompact B)
    (sep : ∀ x ∈ A, ∀ y ∈ B, ∃ f, Acts W f ∧ f x ≠ f y) :
    ∃ f, Acts W f ∧ (∀ x ∈ A, f x = 1) ∧ (∀ y ∈ B, f y = 0) := by
  refine ha.induction_on ?_ ?_ ?_ ?_
  · exact ⟨1-1, one_acts.compl, by simp, by simp⟩
  · rintro s t sub ⟨f,h,p,q⟩
    exact ⟨f,h,fun x hx => p x (sub hx),q⟩
  · rintro s t ⟨f,h,p,q⟩ ⟨g,h',p',q'⟩
    refine ⟨1-(1-f)*(1-g), (h.compl.mul h'.compl).compl, ?_, ?_⟩
    · rintro x (hx|hx)
      · simp [p x hx]
      · simp [p' x hx]
    · intro y hy
      simp [q y hy,q' y hy]
  · intro x hx
    obtain ⟨g,hg,u,v⟩ := point hb (sep x hx)
    exact ⟨{z | g z = 1}, mem_nhdsWithin_of_mem_nhds ((hg.1.isOpen_fiber 1).mem_nhds u),
      g,hg,fun _ hz => hz,v⟩

/-- If v is supported on A ∪ B and every cross-pair is separated by a
locally constant multiplier preserving W, the part of v on A belongs to W. -/
theorem cut {A B : Set X} (ha : IsCompact A) (hb : IsCompact B)
    (sep : ∀ x ∈ A, ∀ y ∈ B, ∃ f, Acts W f ∧ f x ≠ f y)
    {v : X → k} (hv : v ∈ W) (supp : Function.support v ⊆ A ∪ B) :
    A.indicator v ∈ W := by
  obtain ⟨f,act,h,q⟩ := separate ha hb sep
  have eq : A.indicator v = f * v := by
    ext x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, Pi.mul_apply, h x hx, one_mul]
    rw [Set.indicator_of_notMem hx, Pi.mul_apply]
    by_cases zero : v x = 0
    · rw [zero, mul_zero]
    rw [q x ((supp zero).resolve_left hx), zero_mul]
  rw [eq]
  exact act.2 _ hv

section Shears
variable {P ι : Type*} [Field P]

/-- The rank-one matrix x xᵗ determines the column up to a single sign. -/
theorem same_sign {x y : ι → P} (h : ∀ i j, x i * x j = y i * y j) :
    x = y ∨ x = -y := by
  by_cases nz : ∃ i, y i ≠ 0
  · obtain ⟨i,hi⟩ := nz
    rcases mul_self_eq_mul_self_iff.mp (h i i) with e|e
    · left
      funext j
      apply mul_left_cancel₀ hi
      exact e ▸ h i j
    · right
      funext j
      apply mul_left_cancel₀ hi
      have d := h i j
      rw [e, neg_mul, neg_eq_iff_eq_neg] at d
      rw [Pi.neg_apply, mul_neg, d]
  · left
    funext i
    have zero : y i = 0 := by_contra fun ne => nz ⟨i,ne⟩
    simpa [zero] using h i i

variable [TopologicalSpace P]

theorem shear_separates {W : Submodule k ((ι → P) → k)}
    (ψ : Multiplicative P →* kˣ) (nontrivial : ∃ t : P, ψ (.ofAdd t) ≠ 1)
    (shears : ∀ (a : P) (i j : ι), Acts W (fun x => (ψ (.ofAdd (a * (x i * x j))) : k)))
    (x y : ι → P) (n₁ : x ≠ y) (n₂ : x ≠ -y) :
    ∃ f, Acts W f ∧ f x ≠ f y := by
  have diff : ¬ ∀ i j, x i * x j = y i * y j :=
    fun h => (same_sign h).elim n₁ n₂
  obtain ⟨i,bad⟩ := not_forall.mp diff
  obtain ⟨j,ne⟩ := not_forall.mp bad
  obtain ⟨t,ht⟩ := nontrivial
  let a := t / (x i * x j - y i * y j)
  refine ⟨_,shears a i j, ?_⟩
  intro eq
  have eq' : ψ (.ofAdd (a * (x i * x j))) = ψ (.ofAdd (a * (y i * y j))) :=
    Units.ext eq
  have d : a * (x i * x j) - a * (y i * y j) = t := by
    rw [← mul_sub]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
  apply ht
  rw [← d, sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, map_inv, eq', mul_inv_cancel]

/-- The shear multipliers ψ(a xᵢ xⱼ) allow cutting out any compact part of
the support separated from the remainder even after identifying x and -x. -/
theorem shear_cut {W : Submodule k ((ι → P) → k)}
    (ψ : Multiplicative P →* kˣ) (nontrivial : ∃ t : P, ψ (.ofAdd t) ≠ 1)
    (shears : ∀ (a : P) (i j : ι), Acts W (fun x => (ψ (.ofAdd (a * (x i * x j))) : k)))
    {A B : Set (ι → P)} (ha : IsCompact A) (hb : IsCompact B)
    (apart : ∀ x ∈ A, ∀ y ∈ B, x ≠ y ∧ x ≠ -y)
    {v : (ι → P) → k} (hv : v ∈ W) (supp : Function.support v ⊆ A ∪ B) :
    A.indicator v ∈ W := by
  refine cut ha hb ?_ hv supp
  intro x hx y hy
  obtain ⟨n₁,n₂⟩ := apart x hx y hy
  exact shear_separates ψ nontrivial shears x y n₁ n₂

end Shears

end ACSP.Projection

