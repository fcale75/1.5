import ACSP.DepthFixedSum

/-! # Two distinct eigenvalues of a commuting operator separate the cyclic spans -/
namespace ACSP.Sp.Parameter.Depth
open Module Weil
noncomputable section
variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
    (ρ : G →* V ≃ₗ[k] V)

def TwoOrbits (B : Submodule k V) : Prop :=
  ∃ x y : V, x ∈ B ∧ y ∈ B ∧ x ≠ 0 ∧ y ≠ 0 ∧ Cancels ρ x ∧ Cancels ρ y ∧
    Disjoint (orbit ρ x) (orbit ρ y)

variable (T : V →ₗ[k] V) (eq : ∀ g x, T (ρ g x) = ρ g (T x))

include eq in
theorem eigen_orbit {x : V} {t : k} (e : T x = t • x) {z : V} (h : z ∈ orbit ρ x) :
    T z = t • z := by
  have sub : orbit ρ x ≤ (T - t • LinearMap.id).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    simp [LinearMap.mem_ker,eq,e]
  simpa [LinearMap.mem_ker,sub_eq_zero] using sub h

def MovedEigenvector (B : Submodule k V) (t : k) : Prop :=
  ∃ (m : V) (g : G) (r : ℕ), m ∈ B ∧ ρ g m ∈ B ∧ T m = t • m ∧
    ρ g m ≠ m ∧ (r:k) ≠ 0 ∧ ρ (g^r) m = m

include eq in
theorem two_orbits {B : Submodule k V} {t s : k} (ne : t ≠ s)
    (u : MovedEigenvector ρ T B t) (w : MovedEigenvector ρ T B s) :
    TwoOrbits ρ B := by
  obtain ⟨m,g,r,hm,hg,em,mg,ur,pr⟩ := u
  obtain ⟨n,h,l,hn,hh,en,nh,ul,pl⟩ := w
  refine ⟨_,_,B.sub_mem hg hm,B.sub_mem hh hn,sub_ne_zero.mpr mg,sub_ne_zero.mpr nh,
    difference_cancels ρ g m r ur pr,difference_cancels ρ h n l ul pl,?_⟩
  have a : T (ρ g m - m) = t • (ρ g m - m) := by rw [map_sub,eq,em,map_smul,smul_sub]
  have b : T (ρ h n - n) = s • (ρ h n - n) := by rw [map_sub,eq,en,map_smul,smul_sub]
  apply Submodule.disjoint_def.mpr
  intro z hz hz'
  have e : (t-s) • z = 0 := by
    rw [sub_smul,← eigen_orbit ρ T eq a hz,← eigen_orbit ρ T eq b hz',sub_self]
  exact (smul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ne)

end
end ACSP.Sp.Parameter.Depth
