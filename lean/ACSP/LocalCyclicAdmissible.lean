import ACSP.LocalFixedDetection

/-! # Finding a simple local subrepresentation at a specified compact open level -/
namespace ACSP.ClassSet
open Filter Topology Weil Detection Picard Module
open scoped TensorProduct MonoidAlgebra
noncomputable section
variable {A G K X E : Type} [Group A] [Group G] [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup E] [Module K E]
    (v : Factor G A) (π : A →* X ≃ₗ[K] X) (τ : G →* E ≃ₗ[K] E)

variable [TopologicalSpace A] [IsTopologicalGroup A] [TopologicalSpace G]
    [IsTopologicalGroup G] [TotallyDisconnectedSpace G]
    (inc : Continuous v.incl) (sm : Smooth π)
    (irr : ∀ W, Stable π W → W ≠ ⊥ → W = ⊤)
    {U : OpenSubgroup G} (cp : IsCompact (U : Set G))
    {x : X} (hx : x ∈ fixedSpace (π.comp v.incl) U.toSubgroup) (nx : x ≠ 0)
variable [LocallyCompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    (pr : Continuous v.proj) (ad : Admissible π)

omit [IsTopologicalGroup G] [TotallyDisconnectedSpace G] in
include inc sm pr ad in
theorem cyclic_finite (x : X) (U : OpenSubgroup G) :
    FiniteDimensional K (cyclic (π.comp v.incl) x ⊓ fixedSpace (π.comp v.incl) U.toSubgroup :
      Submodule K X) := by
  let b (a : A) := a * (v.incl (v.proj a))⁻¹
  have cb : Continuous b := continuous_id.mul (inc.comp pr).inv
  have nb : ∀ᶠ a in 𝓝 (1 : A), π (b a) x = x := by
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp ((sm x).comp_continuous cb) 1]
      with a ha
    exact ha.trans (by simp [b])
  have nu : ∀ᶠ a in 𝓝 (1 : A), v.proj a ∈ U :=
    (U.isOpen.preimage pr).mem_nhds (by change v.proj 1 ∈ U; rw [map_one]; exact U.one_mem)
  obtain ⟨V,cv,small⟩ := compact_level (nb.and nu)
  have := ad V cv
  apply Submodule.finiteDimensional_of_le (S₂ := fixedSpace π V.toSubgroup)
  intro y hy a ha
  obtain ⟨hb,hu⟩ := small ha
  have sub : cyclic (π.comp v.incl) x ≤ ((π (b a)).toLinearMap - LinearMap.id).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    change π (b a) (π (v.incl g) x) - π (v.incl g) x = 0
    have ker : v.proj (b a) = 1 := (awayPart v a).property
    rw [← LinearEquiv.mul_apply,← map_mul,← (v.apart g (b a) ker).eq,map_mul,
      LinearEquiv.mul_apply,hb,sub_self]
  have eq : π (b a) y = y := sub_eq_zero.mp (sub hy.1)
  have h : π (v.incl (v.proj a)) y = y := hy.2 _ hu
  calc
    π a y = π (b a * v.incl (v.proj a)) y := by rw [show b a * _ = a from awayPart_mul v a]
    _ = y := by rw [map_mul,LinearEquiv.mul_apply,h,eq]

variable [CharZero K]
include inc sm pr ad irr cp hx nx in
theorem minimal_local :
    ∃ y ∈ cyclic (π.comp v.incl) x, y ∈ fixedSpace (π.comp v.incl) U.toSubgroup ∧ y ≠ 0 ∧
      ∀ Z ≤ cyclic (π.comp v.incl) y, Stable (π.comp v.incl) Z → Z ≠ ⊥ →
        Z = cyclic (π.comp v.incl) y := by
  classical
  let σ := π.comp v.incl
  let S := fixedSpace σ U.toSubgroup
  let P (n : ℕ) := ∃ y ∈ cyclic σ x, y ∈ S ∧ y ≠ 0 ∧
    finrank K (cyclic σ y ⊓ S : Submodule K X) = n
  have ex : ∃ n, P n := ⟨_,x,(generator σ x).property,hx,nx,rfl⟩
  obtain ⟨y,hy,fy,ny,dim⟩ := Nat.find_spec ex
  refine ⟨y,hy,fy,ny,?_⟩
  intro Z le st ne
  obtain ⟨z,hz,fz,nz⟩ := local_fixed_detection v π inc sm irr cp hx nx Z st ne
  have sub (w : X) (T : Submodule K X) (ht : Stable σ T) (hw : w ∈ T) : cyclic σ w ≤ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact ht g w hw
  have zx := sub y _ (Generation.orbit_stable σ x) hy (le hz)
  have small := sub z Z st hz
  have : FiniteDimensional K (cyclic σ y ⊓ S : Submodule K X) :=
    cyclic_finite v π inc sm pr ad y U
  have eq : cyclic σ z ⊓ S = cyclic σ y ⊓ S := by
    apply Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (small.trans le))
    rw [dim]
    exact Nat.find_min' ex ⟨z,zx,fz,nz,rfl⟩
  have m : y ∈ cyclic σ z ⊓ S := by rw [eq]; exact ⟨(generator σ y).property,fy⟩
  exact le_antisymm le (sub y Z st (small m.1))

end
end ACSP.ClassSet
