import ACSP.OrbitCharacters

/-! # Detecting a finite sum by torus eigenfunctions

Given a nonzero coefficient at x, remove a different point y by
multiplying the sum by f - f(y), with f an eigenfunction separating
x and y. Each product of two eigenfunctions is again an eigenfunction.
The induction uses only the size of the support. -/
namespace ACSP.Picard.OrbitCharacters
noncomputable section
variable (T : Type) [CommGroup T] {X K : Type} [MulAction T X]
    [Field K] [IsAlgClosed K] [CharZero K]

theorem detect_sum (s : Finset X) (b : X → K) (x : X) (hx : x ∈ s) (nz : b x ≠ 0) :
    ∃ (χ : T →* Kˣ) (f : X → K), (∀ a z, f (a • z) = (χ a).val * f z) ∧
      ∑ i ∈ s, b i * f i ≠ 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    by_cases h : ∀ y ∈ s, y = x
    · refine ⟨1,fun _ => 1,by simp,?_⟩
      have one : s = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hx,h⟩
      simpa only [one,Finset.sum_singleton,mul_one] using nz
    push Not at h
    obtain ⟨y,hy,ne⟩ := h
    obtain ⟨χ,f,hf,act⟩ := separate_points K T x y ne
    let c (i : X) := b i * (f i - f y)
    have cx : c x ≠ 0 := mul_ne_zero nz (sub_ne_zero.mpr hf)
    obtain ⟨ψ,g,ag,hg⟩ := ih (s.erase y) (Finset.erase_ssubset hy) c
      (Finset.mem_erase.mpr ⟨ne.symm,hx⟩) cx
    by_cases z : ∑ i ∈ s, b i * g i = 0
    · refine ⟨χ*ψ,fun i => f i * g i,?_,fun e => hg ?_⟩
      · intro a i
        dsimp only
        rw [act,ag,MonoidHom.mul_apply,Units.val_mul]
        ring
      have eq (i : X) : c i * g i = b i * (f i * g i) - f y * (b i * g i) := by
        unfold c
        ring
      have erase := Finset.sum_erase_add s (fun i => c i * g i) hy
      rw [show c y = 0 by simp [c],zero_mul,add_zero] at erase
      rw [erase,Finset.sum_congr rfl (fun i _ => eq i),
        Finset.sum_sub_distrib,← Finset.mul_sum,z,mul_zero,sub_zero]
      exact e
    exact ⟨ψ,g,ag,z⟩

theorem detect (b : X →₀ K)
    (h : ∀ (χ : T →* Kˣ) (f : X → K), (∀ a z, f (a • z) = (χ a).val * f z) →
      b.sum (fun i c => c * f i) = 0) : b = 0 := by
  ext x
  by_contra nz
  obtain ⟨χ,f,act,n⟩ := detect_sum T b.support b x (Finsupp.mem_support_iff.mpr nz) nz
  exact n (h χ f act)

end
end ACSP.Picard.OrbitCharacters
