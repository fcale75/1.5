import ACSP.PermutationPair

/-!
# A prime splitting one quadratic field but not another

Two distinct quadratic characters with nontrivial second character
are separated on the kernel of the first. A dense family of
Frobenius conjugacy classes meets the required open set.
-/
namespace ACSP.TwoLines
open Filter Topology
noncomputable section
variable {G Q : Type} [Group G] {ε χ : Quadratic G}

theorem separate_element (onto : Function.Surjective χ) (ne : χ ≠ ε) :
    ∃ g, ε g = 1 ∧ χ g ≠ 1 := by
  by_contra! incl
  obtain ⟨w,hw⟩ := onto (Multiplicative.ofAdd (1:ZMod 2))
  have nw : χ w ≠ 1 := by rw [hw]; exact one_ne_zero (α := ZMod 2)
  have ew : ε w ≠ 1 := fun h => nw (incl w h)
  apply ne
  apply MonoidHom.ext
  intro g
  by_cases h : ε g = 1
  · exact (incl g h).trans h.symm
  apply quadratic_eq _ h
  intro eq
  have bad := incl (g*w) (by rw [map_mul]; exact quadratic_mul h ew)
  rw [map_mul,eq,one_mul] at bad
  exact nw bad

theorem conjugate_character {x y : G} (h : IsConj x y) (χ : Quadratic G) : χ y = χ x := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp h
  rw [map_mul,map_mul,map_inv,mul_comm (χ g),mul_inv_cancel_right]

variable [TopologicalSpace G] {frob : Q → G} {good : Set Q} {prime : Q → ℕ}

def DegreeOneDense (frob : Q → G) (good : Set Q) (prime : Q → ℕ) : Prop :=
  ∀ S : Set ℕ, S.Finite → Dense {g | ∃ q ∈ good, prime q ∉ S ∧ IsConj g (frob q)}

theorem DegreeOneDense.at_element (dense : DegreeOneDense frob good prime)
    (lc : IsLocallyConstant ε) (lc' : IsLocallyConstant χ)
    {S : Set ℕ} (fin : S.Finite) (g : G) :
    ∃ q ∈ good, prime q ∉ S ∧ ε (frob q) = ε g ∧ χ (frob q) = χ g := by
  have near : ∀ᶠ x in 𝓝 g, ε x = ε g ∧ χ x = χ g :=
    ((IsLocallyConstant.iff_eventually_eq _).mp lc _).and
      ((IsLocallyConstant.iff_eventually_eq _).mp lc' _)
  obtain ⟨_,⟨q,hq,nq,h⟩,e,e'⟩ := (dense S fin).inter_nhds_nonempty near
  exact ⟨q,hq,nq,(conjugate_character h _).trans e,(conjugate_character h _).trans e'⟩

theorem DegreeOneDense.distinguish (dense : DegreeOneDense frob good prime)
    (lc : IsLocallyConstant ε) (lc' : IsLocallyConstant χ)
    (onto : Function.Surjective χ) (ne : χ ≠ ε) {S : Set ℕ} (fin : S.Finite) :
    ∃ q ∈ good, prime q ∉ S ∧ ε (frob q) = 1 ∧ χ (frob q) ≠ 1 := by
  obtain ⟨g,eg,cg⟩ := separate_element onto ne
  obtain ⟨q,hq,nq,e,c⟩ := dense.at_element lc lc' fin g
  exact ⟨q,hq,nq,e.trans eg,c ▸ cg⟩

end
end ACSP.TwoLines
