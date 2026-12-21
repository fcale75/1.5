import ACSP.DegreeOneExistence
import ACSP.SplitPrime

/-! # A common split prime for finitely many residual systems

Work over a normal closure. Prescribing the action on the roots of unity
along with the residual images makes the rational prime one modulo ℓ.
The degree-one form of Chebotarev ensures complete splitting.
-/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain Filter Topology Auxiliary Hermitian IntermediateField
open Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.AtOdd
noncomputable section
variable {L : Type} [Field L] [NumberField L] {ℓ : ℕ} [Fact ℓ.Prime]
local notation "Pl" => HeightOneSpectrum (𝓞 L)
local notation "Ω" => AlgebraicClosure L

theorem one_mod_of_fixed {v : Pl} (hv : degreeOne v) (ne : ℓ ≠ below v)
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ ℓ) {g : Galois L}
    (conj : IsConj g (frobeniusAt v)) (fix : g ζ = ζ) :
    (below v : ZMod ℓ) = 1 := by
  have : Fact (below v).Prime := ⟨below_prime v⟩
  have norm : v.asIdeal.absNorm = below v := by rw [norm_prime,hv.2.1,pow_one]
  have e : hζ.autToPow L g = hζ.autToPow L (frobeniusAt v) := by
    obtain ⟨u,eq⟩ := isConj_iff.mp ((hζ.autToPow L).map_isConj conj)
    rw [← eq,mul_comm u,mul_inv_cancel_right]
  have pow : ζ ^ below v = ζ := by
    rw [← Progression.frobenius_power norm ne hζ,← hζ.autToPow_spec L,← e,hζ.autToPow_spec L,fix]
  apply ZMod.val_injective
  apply hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [ZMod.val_natCast,ZMod.val_one,pow_one]
  exact (show ζ ^ (below v % ℓ) = ζ ^ below v from hζ.eq_orderOf.symm ▸ pow_mod_orderOf ζ (below v)).trans pow

variable {J A : Type} [Finite J]

theorem simultaneous_frobenius (f : J → Galois L → A) (lc : ∀ i, IsLocallyConstant (f i))
    (g : Galois L) (fix : ∀ ζ : Ω, ζ^ℓ = 1 → g ζ = ζ) (S : Set ℕ) (fin : S.Finite) :
    ∃ v : Pl, degreeOne v ∧ below v ∉ S ∧ (below v : ZMod ℓ) = 1 ∧
      ∃ h, IsConj h (frobeniusAt v) ∧ ∀ i, f i h = f i g := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω ℓ
  have near : ∀ᶠ h in 𝓝 g, h ζ = ζ ∧ ∀ i, f i h = f i g := by
    have op := stabilizer_isOpen_of_isIntegral (K := L) ζ
    have mem : g ∈ MulAction.stabilizer (Galois L) ζ := fix ζ hζ.pow_eq_one
    have first : ∀ᶠ h in 𝓝 g, h ζ = ζ := op.mem_nhds mem
    exact first.and (eventually_all.mpr fun i => (lc i).eventually_eq g)
  have dense := degree_one_dense L (insert ℓ S) (fin.insert ℓ) g
  obtain ⟨h,⟨hz,values⟩,v,hv,out,conj⟩ := mem_closure_iff_nhds.mp dense _ near
  exact ⟨v,hv,fun m => out (Or.inr m),
    one_mod_of_fixed hv (fun e => out (Or.inl e.symm)) hζ conj hz,h,conj,values⟩

attribute [local instance] PrimeTopology.field PrimeTopology.charZero

theorem split_of_normal [Normal ℚ L] {v : Pl} (hv : degreeOne v)
    [Fact (below v).Prime] : SplitAt L (below v) := by
  obtain ⟨_,e,_,_⟩ := hv.2.2.1
  let i := e.toRingHom.comp (algebraMap L (v.adicCompletion L))
  intro x
  have s := (Normal.splits (inferInstance : Normal ℚ L) x).map i
  rwa [Polynomial.map_map,show i.comp (algebraMap ℚ L) = algebraMap ℚ ℚ_[below v] from
    Subsingleton.elim _ _] at s

end
end ACSP.FiniteIdeles
