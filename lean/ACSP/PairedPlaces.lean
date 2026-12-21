import ACSP.PrimesAbove
import ACSP.UnitaryRoots

/-!
# The two primes of the quadratic field above each split place

One extension of each embedding of F suffices. The composites
with conjugation give the other half of the list.
-/
namespace ACSP.Auxiliary.EmbeddingPrime
open NumberField IsDedekindDomain HeightOneSpectrum
noncomputable section
variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
local notation "Pl" => HeightOneSpectrum (𝓞 F)

theorem rational (v : HeightOneSpectrum (𝓞 ℚ)) (hp : (p : 𝓞 ℚ) ∈ v.asIdeal) :
    v = place (algebraMap ℚ ℚ_[p]) := by
  obtain ⟨_,h⟩ := cover (fun _ : Unit => algebraMap ℚ ℚ_[p])
    (fun _ _ _ => Subsingleton.elim _ _) (by simp) v hp
  exact h

open QuadraticAlgebra
variable {a : F} [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local notation "I" => F →ₐ[ℚ] ℚ_[p]
local instance : NumberField E := NumberField.of_module_finite F E

theorem quadratic (st : SplitAt F p) (σ : I → E →+* ℚ_[p])
    (ext : ∀ i (x : F), σ i (algebraMap F E x) = i x)
    (v : HeightOneSpectrum (𝓞 E)) (hp : (p : 𝓞 E) ∈ v.asIdeal) :
    ∃ i, v = place (σ i) ∨ v = place ((σ i).comp (starRingEnd E)) := by
  let τ : (I) × Bool → E →+* ℚ_[p] := fun j =>
    if j.2 then (σ j.1).comp (starRingEnd E) else σ j.1
  have real (i : I) (b : Bool) (x : F) :
      τ (i,b) (algebraMap F E x) = i x := by
    cases b
    · exact ext i x
    change σ i (star (algebraMap F E x)) = _
    have e : star (algebraMap F E x) = algebraMap F E x := by
      change star (⟨x,0⟩ : E) = _
      rw [star_mk,zero_mul,add_zero,neg_zero]
      rfl
    rw [e,ext]
  have unequal (i : I) : τ (i,false) ≠ τ (i,true) := by
    intro e
    have h := RingHom.congr_fun e (omega : E)
    have bad : (omega : E) = star (omega : E) := (σ i).injective h
    have b : (1 : F) = -1 := congrArg QuadraticAlgebra.im bad
    norm_num at b
  have inj : Function.Injective τ := by
    rintro ⟨i,b⟩ ⟨j,c⟩ e
    have same : i = j := by
      ext x
      rw [← real i b,← real j c,e]
    subst j
    cases b <;> cases c
    · rfl
    · exact False.elim (unequal i e)
    · exact False.elim (unequal i e.symm)
    · rfl
  have card : Fintype.card ((I) × Bool) = Module.finrank ℚ E := by
    rw [Fintype.card_prod,st.count,Fintype.card_bool,← Module.finrank_mul_finrank ℚ F E,
      finrank_eq_two]
  obtain ⟨⟨i,b⟩,e⟩ := cover τ inj card v hp
  exact ⟨i,by cases b; exact Or.inl e; exact Or.inr e⟩

end
end ACSP.Auxiliary.EmbeddingPrime
