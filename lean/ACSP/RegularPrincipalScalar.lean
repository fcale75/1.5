import ACSP.PivotLocus

/-! # Scalar endomorphisms of a regular split principal series

In each three by three block force the entries (2,0), (1,0), (2,1)
to vanish, in that order. The final support is the upper triangular
subgroup, where evaluation at the identity determines every value.
No irreducibility or semisimplicity of the induction is needed.
-/
namespace ACSP.Picard.Sim.Pivot
open Matrix Principal
open scoped Matrix Classical
noncomputable section
variable {t : ℕ} [Fact t.Prime] {I k : Type} [Field k] [Fintype I]
    {χ : Torus ℚ_[t] I →* kˣ} (tk : (t:k) ≠ 0) (m : ℕ)
    (dist : DistinctOnUnits χ (direction (t := t) ℚ_[t] m))
    (l : space (upper ℚ_[t] I) diag χ →ₗ[k] k) (law : covariant l)
local notation "F" => ℚ_[t]
local notation "G" => GroupAt ℚ_[t] I

include tk dist law in
theorem triangular_support (J : Finset I) :
    ∃ S : Set G, Locus S ∧ supported l S ∧
      ∀ g ∈ S, ∀ v ∈ J, (blockMap v g).IsUpperTriangular := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨Set.univ,⟨isClosed_univ,fun _ _ _ _ => ⟨trivial,trivial⟩⟩,?_,by simp⟩
    intro f hf
    rw [show f = 0 from Subtype.ext (funext fun g => hf g trivial),map_zero]
  | @insert v J _ ih =>
    obtain ⟨S,hs,prev,tri⟩ := ih
    have h₀ := restrict_pivot l tk law m dist hs prev v 0 2 (by decide)
      (by intros; omega) (by intros; omega)
    have s₀ := hs.inter (rect_locus v 0 2)
    have h₁ := restrict_pivot l tk law m dist s₀ h₀ v 0 1 (by decide)
      (by intros; omega) (fun _ hg i hi => hg.2 i 0 (by omega) le_rfl)
    have s₁ := s₀.inter (rect_locus v 0 1)
    have h₂ := restrict_pivot l tk law m dist s₁ h₁ v 1 2 (by decide)
      (fun _ hg j hj => hg.2 2 j (by decide) (by omega)) (by intros; omega)
    refine ⟨_,s₁.inter (rect_locus v 1 2),h₂,fun g hg w hw => ?_⟩
    rcases Finset.mem_insert.mp hw with rfl | mem
    · intro i j lt
      change j < i at lt
      by_cases z : j = 0
      · exact hg.1.2 i j (by omega) (by omega)
      exact hg.2 i j (by omega) (by omega)
    exact tri g hg.1.1.1 w mem

include tk dist law in
theorem identity_support : supported l {1} := by
  obtain ⟨S,_,prev,tri⟩ := triangular_support tk m dist l law Finset.univ
  intro f hf
  apply prev
  intro g hg
  choose u hu d eq using fun i => upper_split (g.2 i) (tri g hg i (Finset.mem_univ i))
  have h : g = (1,u) * diag (g.1,d) := Prod.ext (one_mul _).symm (funext eq)
  rw [h,← mul_one ((1,u) * diag (g.1,d)),f.property.2 _ (mem_upper.mpr ⟨rfl,hu⟩),
    hf 1 rfl,mul_zero]

include tk dist in
theorem regular_scalar (D : Module.End k (space (upper F I) diag χ))
    (comm : ∀ g f, series (upper F I) diag χ g (D f) = D (series (upper F I) diag χ g f)) :
    ∃ c : k, ∀ f, D f = c • f :=
  scalar_of_support (identity_support tk m dist) D comm

end
end ACSP.Picard.Sim.Pivot
