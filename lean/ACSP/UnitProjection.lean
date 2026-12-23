import ACSP.WeilIntegralReduction

/-! # Integral projectors onto clopen subsets

Only division by a unit is allowed. The separating functions must take
distinct values after reduction at the two points. -/
namespace ACSP.UnitProjection

variable {X k : Type*} [TopologicalSpace X] [CommRing k]
variable {W : Submodule k (X → k)}

/-- Multiplication by f preserves the specified submodule. -/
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

private lemma normalized {x y : X} {f : X → k} (a : Acts W f) (ne : IsUnit (f x - f y)) :
    ∃ g, Acts W g ∧ g x = 1 ∧ g y = 0 := by
  obtain ⟨u,hu⟩ := ne
  let c := (u⁻¹).val
  let g : X → k := fun t => c * (f t - f y)
  have act : Acts W g := by
    refine ⟨a.1.comp (fun b => c * (b - f y)), ?_⟩
    intro v hv
    have e : g * v = c • (f * v - (f y) • v) := by
      ext t
      simp only [Pi.mul_apply, g, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, mul_assoc, sub_mul]
    rw [e]
    exact W.smul_mem c (W.sub_mem (a.2 _ hv) (W.smul_mem _ hv))
  exact ⟨g, act, by change c * (f x - f y) = 1; rw [← hu]; exact u.inv_val, by simp [g]⟩

private lemma point {x : X} {B : Set X} (compact : IsCompact B)
    (sep : ∀ y ∈ B, ∃ f, Acts W f ∧ IsUnit (f x - f y)) :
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
    (sep : ∀ x ∈ A, ∀ y ∈ B, ∃ f, Acts W f ∧ IsUnit (f x - f y)) :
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
    (sep : ∀ x ∈ A, ∀ y ∈ B, ∃ f, Acts W f ∧ IsUnit (f x - f y))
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

end ACSP.UnitProjection
