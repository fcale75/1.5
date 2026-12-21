import ACSP.AdjointDegree
import ACSP.WildScalarTransfer
import ACSP.QuadraticArtin

/-! # Local comparison by the adjoint formal degree

The auxiliary representation can have monodromy. Compatibility with
the global Galois representation is needed only for traces on wild inertia.
-/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain Hecke Matrix QuadraticForms
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  LocalInertia.closureNorm LocalInertia.ultra proper
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {p : ℕ}
local notation "K₂" => PadicAlgCl 2
local notation "L" => v.adicCompletion F
local notation "P" => arithmeticPrimes F
local notation "R" => quadraticReciprocity F

def DegreeComparison (v : HeightOneSpectrum (𝓞 F))
    (ρ : Galois F →* GL (Fin 2) K₂) (d : ℕ) : Prop :=
  ∃ (ι : K₂ →+* ℂ) (τ : Gal(AlgebraicClosure (v.adicCompletion F)/v.adicCompletion F) →*
      GL (Fin 2) ℂ),
    Finite (τ.comp (LocalInertia.wild (v.adicCompletion F)).subtype).range ∧
    (∀ g ∈ LocalInertia.wild (v.adicCompletion F),
      (τ g).val.trace = ι (ρ ((P).decomposition v g)).val.trace) ∧
    LocalInertia.TameDegree τ ((P).lift v) v.asIdeal.absNorm d

theorem DegreeComparison.bound {ρ : Galois F →* GL (Fin 2) K₂} {d : ℕ}
    (deg : DegreeComparison v ρ d) (pos : 0 < d)
    (prime : p.Prime) (odd : Odd p) (over : (p : 𝓞 F) ∈ v.asIdeal)
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j)) (sc : WildReciprocity.Scalar R v ρ) :
    d ≤ 2 := by
  obtain ⟨ι,τ,fin,tr,eq⟩ := deg
  have gt : 1 < v.asIdeal.absNorm := by
    have nz := mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
    have ne := mt (Ideal.absNorm_eq_one_iff (I := v.asIdeal)).mp v.isPrime.ne_top
    omega
  refine eq.bound gt pos (Progression.primes_arithmetic prime_progressions v) ?_
  let σ := (ρ.comp ((P).decomposition v)).comp (LocalInertia.wild L).subtype
  intro g hg
  exact Wild.scalar_transfer σ _ ι fin (fun x => tr x.val x.property)
    (fun x => sc.odd_order prime odd over ct ⟨(P).decomposition v x.val,x.val,x.property,rfl⟩)
    ⟨g,hg⟩

end
end ACSP.FiniteIdeles
