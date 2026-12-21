import ACSP.OddMatrixLevel
import ACSP.WeilIntegralBall
import ACSP.ThetaLevel

/-!
# Recovering the local ring from the initial compact open

The lower scalar shears recover each element of the subring as a
single matrix entry. This gives the bound and openness used to
construct the integral ball in the local representation.
-/
namespace ACSP.Arithmetic.OddProduct
open Matrix Sp Sp.Parameter
noncomputable section
variable {R G I J : Type} [Group R] [Group G] [TopologicalSpace G]
    [Fintype I] [DecidableEq I] {P : J → Type} [∀ j, NontriviallyNormedField (P j)]
    {ρ : R →* G} {U : OpenSubgroup G} {v : J} {r : R}
    {B : OddProduct U I P} {ι : GroupSp I (P v) →* G}

theorem single_place (B : OddProduct U I P) (v : J) (t : P v) (ht : t ∈ B.O v) :
    ∃ s : U.toSubgroup, B.π v s.val = bottomScalar I t := by
  classical
  let g := Function.update (fun j : J => (1 : GroupSp I (P j))) v (bottomScalar I t)
  have good : ∀ j a b, (g j).val a b ∈ B.O j := by
    intro j
    by_cases p : j = v
    · subst j
      rw [show g v = bottomScalar I t from Function.update_self _ _ _]
      change ∀ a b, fromBlocks 1 0 (t • (1 : Matrix I I (P v))) 1 a b ∈ B.O v
      rintro (a|a) (b|b) <;> simp [Matrix.one_apply] <;> split <;> simp [ht]
    rw [show g j = 1 from Function.update_of_ne p _ _]
    intro a b
    change (1 : Matrix (I ⊕ I) (I ⊕ I) (P j)) a b ∈ B.O j
    rw [Matrix.one_apply]
    split <;> simp
  obtain ⟨s,hs⟩ := B.full g good
  exact ⟨s,(hs v).trans (Function.update_self _ _ _)⟩

theorem ring (L : B.Local v) (H : Theta.Level ρ U (B.π v) ι r)
    (integral : ∀ g ∈ U, ∀ a b, (B.π v g).val a b ∈ B.O v) :
    Sp.Parameter.Integral (B.O v) := by
  let i := B.axis
  have entry (t : P v) : (bottomScalar I t).val (.inr i) (.inl i) = t := by
    change (t • (1 : Matrix I I (P v))) i i = t
    simp
  constructor
  · intro t ht
    obtain ⟨g,e⟩ := B.single_place v t ht
    have h := L.bounded g (.inr i) (.inl i)
    rwa [e,entry] at h
  have eq : (B.O v : Set (P v)) = (fun t => ι (bottomScalar I t)) ⁻¹' (U : Set G) := by
    ext t
    constructor
    · intro ht
      obtain ⟨g,e⟩ := B.single_place v t ht
      change ι (bottomScalar I t) ∈ U
      rw [← e]
      exact H.le (H.integral _ g.property)
    intro ht
    have h := integral (ι (bottomScalar I t)) ht (.inr i) (.inl i)
    rwa [H.right,entry] at h
  rw [eq]
  exact U.isOpen.preimage (H.ct.comp continuous_lower)

end
end ACSP.Arithmetic.OddProduct
