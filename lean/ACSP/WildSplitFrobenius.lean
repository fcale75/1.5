import ACSP.SimultaneousFrobenius
import ACSP.LocalWeilArtin

/-! # Moving a wild inertia element to a common split Frobenius -/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain Filter Topology Auxiliary LocalInertia
open Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.AtOdd
noncomputable section
attribute [local instance] LocalInertia.closureNorm LocalInertia.ultra
variable {L : Type} [Field L] {p ℓ : ℕ} [hp : Fact p.Prime] [hl : Fact ℓ.Prime]
local notation "Ω" => AlgebraicClosure L
local notation "K" => AlgebraicClosure ℚ_[p]

theorem wild_fixes_roots (ne : ℓ ≠ p) {w : weil p} (hw : w ∈ weilWild p)
    {y : K} (hy : y^ℓ = 1) : w.val.1 y = y := by
  have norm : ‖(ℓ : K)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K),norm_base]
    exact Padic.norm_natCast_eq_one_iff.mpr
      (hp.out.coprime_iff_not_dvd.mpr (fun h => ne ((Nat.prime_dvd_prime_iff_eq hp.out hl.out).mp h).symm))
  have inh : w.val.1 ∈ inertia ℚ_[p] := wild_inertia hw.1
  exact RationalPlace.separate norm (by rw [← map_pow,hy,map_one]) hy
    (inh y (RationalPlace.unit_norm hl.out.ne_zero hy).le)

variable (ι : L →+* ℚ_[p]) (j : AlgebraicClosure L →+* AlgebraicClosure ℚ_[p])
    (base : ∀ x : L, j (algebraMap L (AlgebraicClosure L) x) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (ι x))

include base in
theorem restrict_weil (w : weil p) :
    ∃ g : Galois L, ∀ x : Ω, j (g x) = w.val.1 (j x) := by
  apply Progression.conjugate j (w.val.1.toRingEquiv.toRingHom.comp j)
  intro x
  change w.val.1 (j (algebraMap L Ω x)) = _
  rw [base,w.val.1.commutes]

variable [NumberField L] [Normal ℚ L] {J A : Type} [Finite J]
local notation "Pl" => HeightOneSpectrum (𝓞 L)

include base in
theorem wild_split_frobenius (ne : ℓ ≠ p) {w : weil p} (hw : w ∈ weilWild p)
    (f : J → Galois L → A) (lc : ∀ i, IsLocallyConstant (f i)) (S : Set ℕ) (fin : S.Finite) :
    ∃ (g : Galois L) (v : Pl) (_ : Fact (below v).Prime),
      (∀ x : Ω, j (g x) = w.val.1 (j x)) ∧ degreeOne v ∧ below v ∉ S ∧
      SplitAt L (below v) ∧ (below v : ZMod ℓ) = 1 ∧
      ∃ h, IsConj h (frobeniusAt v) ∧ ∀ i, f i h = f i g := by
  obtain ⟨g,act⟩ := restrict_weil ι j base w
  have fix (ζ : Ω) (root : ζ^ℓ = 1) : g ζ = ζ := by
    apply j.injective
    rw [act]
    exact wild_fixes_roots ne hw (by rw [← map_pow,root,map_one])
  obtain ⟨v,hv,out,one,match'⟩ := simultaneous_frobenius f lc g fix S fin
  let fact : Fact (below v).Prime := ⟨below_prime v⟩
  exact ⟨g,v,fact,act,hv,out,split_of_normal hv,one,match'⟩

end
end ACSP.FiniteIdeles
