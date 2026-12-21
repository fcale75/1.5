import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# Affine neighborhoods of a pair of points in Proj

Take positive homogeneous equations f and g for two basic neighborhoods
inside the prescribed open. If neither neighborhood already contains both
points, f and g vanish at opposite points. Equalize their degrees by
taking powers and add. This works over any base ring.
-/
namespace ACSP.Inversion.ProjectivePair
open AlgebraicGeometry AlgebraicGeometry.Proj TopologicalSpace

variable {σ A : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜]

theorem basic {U : (Proj 𝒜).Opens} {x : Proj 𝒜} (hx : x ∈ U) :
    ∃ f : A, ∃ m : ℕ, 0 < m ∧ f ∈ 𝒜 m ∧ x ∈ basicOpen 𝒜 f ∧ basicOpen 𝒜 f ≤ U := by
  obtain ⟨g,hg,hxg⟩ := SetLike.not_le_iff_exists.mp x.not_irrelevant_le
  have mem : x ∈ basicOpen 𝒜 g := hxg
  rw [basicOpen_eq_iSup_proj,Opens.mem_iSup] at mem
  obtain ⟨n,hn⟩ := mem
  have pos : 0 < n := Nat.pos_of_ne_zero (by
    rintro rfl
    rw [(HomogeneousIdeal.mem_irrelevant_iff 𝒜 g).mp hg,basicOpen_zero] at hn
    exact hn)
  obtain ⟨_,⟨a,rfl⟩,ha,le⟩ := Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen 𝒜) hx
  rw [basicOpen_eq_iSup_proj,Opens.mem_iSup] at ha
  obtain ⟨i,hi⟩ := ha
  refine ⟨GradedRing.proj 𝒜 i a * GradedRing.proj 𝒜 n g,i+n,Nat.add_pos_right i pos,
    SetLike.mul_mem_graded (SetLike.coe_mem _) (SetLike.coe_mem _),?_,?_⟩
  · rw [basicOpen_mul]
    exact ⟨hi,hn⟩
  · rw [basicOpen_mul]
    apply inf_le_left.trans
    apply le_trans _ le
    rw [basicOpen_eq_iSup_proj 𝒜 a]
    exact le_iSup (fun j => basicOpen 𝒜 (GradedRing.proj 𝒜 j a)) i

theorem pair {U : (Proj 𝒜).Opens} {x y : Proj 𝒜} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ W : (Proj 𝒜).Opens, IsAffineOpen W ∧ x ∈ W ∧ y ∈ W ∧ W ≤ U := by
  obtain ⟨f,m,hm,hf,xf,lf⟩ := basic 𝒜 hx
  obtain ⟨g,n,hn,hg,yg,lg⟩ := basic 𝒜 hy
  by_cases yf : y ∈ basicOpen 𝒜 f
  · exact ⟨_,isAffineOpen_basicOpen 𝒜 f hf hm,xf,yf,lf⟩
  by_cases xg : x ∈ basicOpen 𝒜 g
  · exact ⟨_,isAffineOpen_basicOpen 𝒜 g hg hn,xg,yg,lg⟩
  rw [← basicOpen_pow 𝒜 f n hn] at xf yf lf
  rw [← basicOpen_pow 𝒜 g m hm] at xg yg lg
  have h : f^n + g^m ∈ 𝒜 (n*m) := by
    apply add_mem
    · exact SetLike.pow_mem_graded n hf
    · rw [mul_comm]
      exact SetLike.pow_mem_graded m hg
  refine ⟨_,isAffineOpen_basicOpen 𝒜 _ h (Nat.mul_pos hn hm),?_,?_,?_⟩
  · rw [mem_basicOpen,not_not] at xg
    intro bad
    exact xf (by simpa using x.asHomogeneousIdeal.toIdeal.sub_mem bad xg)
  · rw [mem_basicOpen,not_not] at yf
    intro bad
    exact yg (by simpa using y.asHomogeneousIdeal.toIdeal.sub_mem bad yf)
  · intro z hz
    by_cases hzf : z ∈ basicOpen 𝒜 (f^n)
    · exact lf hzf
    rw [mem_basicOpen,not_not] at hzf
    exact lg (fun hzg => hz (add_mem hzf hzg))

end ACSP.Inversion.ProjectivePair
