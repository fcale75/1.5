import ACSP.LocalCoefficients

/-!
# A compact support test for a frequency

On a neighborhood of each point with the wrong character, subtract
one scalar from one shear. This kills that neighborhood and preserves
nonvanishing under the detecting functional. Compactness finishes
the argument. The functional only has to transform correctly on the
translates under consideration.
-/
namespace ACSP.Balls
open ClassSet
noncomputable section
variable {T G X P k : Type} [Group T] [Group G] [Field k] [TopologicalSpace X]

theorem compact_test {U : Submodule k (X → k)} (L : (X → k) →ₗ[k] k)
    (m : P → X → k) (χ : P → k) (lc : ∀ r, IsLocallyConstant (m r))
    (act : ∀ r y, y ∈ U → m r * y ∈ U ∧ L (m r * y) = χ r * L y)
    {K : Set X} (cp : IsCompact K)
    {v : X → k} (mem : v ∈ U) (sub : Function.support v ⊆ K) (nz : L v ≠ 0) :
    ∃ x ∈ K, ∀ r, m r x = χ r := by
  by_contra! bad
  let cut := fun S : Set X => ∀ y ∈ U, L y ≠ 0 →
    ∃ z ∈ U, L z ≠ 0 ∧ Function.support z ⊆ Function.support y \ S
  have all : cut K := by
    refine cp.induction_on (p := cut) ?_ ?_ ?_ ?_
    · exact fun y hy h => ⟨y,hy,h,fun _ hx => ⟨hx,by simp⟩⟩
    · intro A B ab h y hy ne
      obtain ⟨z,hz,nz,s⟩ := h y hy ne
      exact ⟨z,hz,nz,fun _ hx => ⟨(s hx).1,fun a => (s hx).2 (ab a)⟩⟩
    · intro A B ha hb y hy ne
      obtain ⟨z,hz,nz,s⟩ := ha y hy ne
      obtain ⟨w,hw,nw,t⟩ := hb z hz nz
      refine ⟨w,hw,nw,fun x hx => ?_⟩
      obtain ⟨hy,ha⟩ := s (t hx).1
      exact ⟨hy,fun h => h.elim ha (t hx).2⟩
    · intro x hx
      obtain ⟨r,ne⟩ := bad x hx
      refine ⟨{t | m r t = m r x},mem_nhdsWithin_of_mem_nhds
        (((lc r).isOpen_fiber _).mem_nhds rfl),?_⟩
      intro y hy ny
      obtain ⟨mu,eq⟩ := act r y hy
      refine ⟨_,U.sub_mem mu (U.smul_mem (m r x) hy),?_,?_⟩
      · rw [map_sub,eq,map_smul,smul_eq_mul,← sub_mul]
        exact mul_ne_zero (sub_ne_zero.mpr ne.symm) ny
      · intro t ht
        change m r t * y t - m r x * y t ≠ 0 at ht
        exact ⟨fun z => ht (by rw [z,mul_zero,mul_zero,sub_self]),
          fun e => ht (by rw [show m r t = m r x from e,sub_self])⟩
  obtain ⟨z,_,ne,s⟩ := all v mem nz
  have zero : z = 0 := by
    funext t
    by_contra ht
    exact (s ht).2 (sub (s ht).1)
  exact ne (by rw [zero,map_zero])

variable {i : G →* T} {R : G → X → k} {b : T → k}

theorem Coeff.detect (h : Coeff i R b) (n : P → G) (m : P → X → k) (χ : P → k)
    (lc : ∀ r, IsLocallyConstant (m r))
    (phase : ∀ r g, R (n r * g) = m r * R g)
    (L : (T → k) →ₗ[k] k)
    (eq : ∀ r g, L (right k (i (n r * g)) b) = χ r * L (right k (i g) b))
    {g : G} (nz : L (right k (i g) b) ≠ 0)
    {K : Set X} (cp : IsCompact K) (sub : Function.support (R g) ⊆ K) :
    ∃ x ∈ K, ∀ r, m r x = χ r := by
  obtain ⟨A,ha⟩ := h
  have e (g : G) : A (R g) = right k (i g) b := funext (ha g)
  let U := Submodule.span k (Set.range R)
  have act (r : P) (y : X → k) (hy : y ∈ U) :
      m r * y ∈ U ∧ (L.comp A) (m r * y) = χ r * (L.comp A) y := by
    induction hy using Submodule.span_induction with
    | mem y h =>
      obtain ⟨s,rfl⟩ := h
      rw [← phase]
      exact ⟨Submodule.subset_span ⟨_,rfl⟩,by simpa only [LinearMap.comp_apply,e] using eq r s⟩
    | zero => simp
    | add y z _ _ hy hz =>
      rw [mul_add,map_add,hy.2,hz.2,map_add,mul_add]
      exact ⟨U.add_mem hy.1 hz.1,rfl⟩
    | smul a y _ hy =>
      rw [mul_smul_comm,map_smul,hy.2,map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm]
      exact ⟨U.smul_mem _ hy.1,rfl⟩
  exact compact_test _ m χ lc act cp (Submodule.subset_span ⟨g,rfl⟩) sub
    (by rwa [LinearMap.comp_apply,e])

end
end ACSP.Balls
