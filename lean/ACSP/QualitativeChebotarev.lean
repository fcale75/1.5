import ACSP.ArchimedeanCutoff

/-! # Frobenius in a prescribed conjugacy class outside a finite set

The proof uses the residue theorem for Dedekind zeta functions and
the geometry of the unit lattice. No prime distribution hypothesis
is needed. This is the existence form, with no assertion of density
among primes ordered by norm.
-/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain PrimeSeries
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)

theorem prime_progressions : PrimeProgressions := norm_twists.progressions

/-- Every specified invertible residue class works. -/
theorem prime_embedding {p : ℕ} [Fact p.Prime]
    (irr : Irreducible (Polynomial.cyclotomic p F)) (a : (ZMod p)ˣ) (b : ℕ) :
    ∃ (q : ℕ) (_ : Fact q.Prime), b < q ∧ (q:ZMod p) = a.val ∧ Nonempty (F →+* ℚ_[q]) :=
  (norm_twists F p irr).embedding a b

theorem qualitative_chebotarev {H : Type} [Group H] [Finite H]
    (π : Galois F →* H) (op : IsOpen (π.ker : Set (Galois F))) (g : Galois F) (b : ℕ) :
    ∃ v : Pl, b < v.asIdeal.absNorm ∧ ∃ t, IsConj t (frobeniusAt v) ∧ π t = π g :=
  Progression.prescribed prime_progressions π op g b

theorem frobenius_away (S : Set Pl) (fin : S.Finite)
    (N : OpenNormalSubgroup (Galois F)) (g : Galois F) :
    ∃ v ∉ S, ∃ t, IsConj t (frobeniusAt v) ∧ g⁻¹*t ∈ N :=
  Progression.finite_class prime_progressions S fin N g

def arithmeticPrimes (F : Type) [Field F] [NumberField F] : FrobeniusPlaces F :=
  Progression.primes prime_progressions F

theorem frobenius_dense {S : Set Pl} (big : S ∈ Filter.cofinite) :
    Dense {g | ∃ v ∈ S, IsConj g (frobeniusAt v)} :=
  (arithmeticPrimes F).dense big

end
end ACSP.FiniteIdeles

