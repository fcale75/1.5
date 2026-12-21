import ACSP.PrimeExclusions

/-! # Primes in progressions from the limits of the norm twists -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

variable {p : ℕ} [hp : Fact p.Prime]
local notation "X" => DirichletCharacter ℂ p

open Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.AtOdd

/-- The pole gives a main term of size ε. All the error terms together
contribute at most the number of characters times ε² in the limit. -/
theorem Regular.prime (h : Regular K p) (c : (ZMod p)ˣ) {S : Set ℕ}
    (fin : S.Finite) (mem : p ∈ S) :
    ∃ v : Pl, degreeOne v ∧ below v ∉ S ∧ c.val = (below v : ZMod p) := by
  by_contra! none
  have d : 0 < (Fintype.card X : ℝ) := by positivity
  obtain ⟨ε,pos,small⟩ := exists_between (inv_pos.mpr d)
  let a := 1+ε
  have ha : 1 < a := by unfold a; linarith
  have zero := no_primes_limit (K := K) ha fin mem c none
  have left := ((h.average_limit ha c).sub zero).norm
  have right := ((((ratio_pole K ha).sub_const 1).pow 2).add (residual_limit K ha)).const_mul
    (Fintype.card X : ℝ)
  have le := le_of_tendsto_of_tendsto left right (h.bound ha c)
  have sub : (a:ℂ)-1 = (ε:ℂ) := by simp [a]
  rw [sub_zero,sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,add_zero,
    show a-1 = ε by unfold a; ring] at le
  rw [← one_div] at small
  have lt := (lt_div_iff₀ d).mp small
  nlinarith [mul_lt_mul_of_pos_right lt pos]

theorem Regular.embedding (h : Regular K p) (c : (ZMod p)ˣ) (b : ℕ) :
    ∃ (q : ℕ) (_ : Fact q.Prime), b < q ∧ (q:ZMod p) = c.val ∧ Nonempty (K →+* ℚ_[q]) := by
  obtain ⟨v,hv,out,e⟩ := h.prime c (Set.finite_Iic (max b p)) (le_max_right b p)
  have gt : max b p < below v := lt_of_not_ge out
  obtain ⟨hq,f,_,_⟩ := hv.2.2.1
  exact ⟨below v,hq,(le_max_left _ _).trans_lt gt,e.symm,
    ⟨f.toRingHom.comp (algebraMap K (v.adicCompletion K))⟩⟩

/-- Nontrivial Dirichlet characters composed with the absolute ideal norm
give twists with a finite nonzero limit at one when Φₚ remains irreducible. -/
def NormTwists : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime],
    Irreducible (Polynomial.cyclotomic p K) → Regular K p

theorem NormTwists.progressions (h : NormTwists) : FiniteIdeles.PrimeProgressions := by
  intro F _ _ q hq irr a _
  exact (h F q irr).embedding a

end
end ACSP.PrimeSeries
