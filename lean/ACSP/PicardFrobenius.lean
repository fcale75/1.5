import ACSP.WildSplitFrobenius
import ACSP.RegularToralParameter
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! # A simultaneous generic prime in the Galois argument for the Picard surface

Index the residual systems and the split factors together by J.
One element of wild inertia is used throughout. A common twist on
each triple has no effect on the genericity test.
-/
namespace ACSP.Picard.Sim
open NumberField IsDedekindDomain FiniteIdeles Auxiliary LocalInertia Matrix Polynomial
open Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.AtOdd
open scoped Matrix
noncomputable section
variable {k I J L : Type} [Field k] [Field L] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
local notation "Ω" => AlgebraicClosure L
local notation "K" => AlgebraicClosure ℚ_[p]
local notation "T" => Torus ℚ_[p] I

def triple (a : Fin 3 → kˣ) : k[X] :=
  ∏ r, (X - C (a r).val)

/-- Neither quotient of a pair of Satake roots is q. -/
def genericTriple (q : ℕ) (P : k[X]) : Prop :=
  ∃ a : Fin 3 → kˣ, P = triple a ∧
    ∀ r s, r ≠ s → (a r).val ≠ (q:k) * (a s).val

theorem common_wild (m : ℕ) :
    ∃ w ∈ weilWild p, artin p w = stepUnit ℚ_[p] m (1 : ZMod p) := by
  apply artin_wild
  refine ⟨(p : PadicInt.subring p)^(2*m),?_⟩
  change 1 + (p:ℚ_[p])^(2*m+1) * (1 : ZMod p).val = _
  rw [ZMod.val_one,Nat.cast_one,mul_one,pow_succ,mul_comm _ (p:ℚ_[p])]
  simp

theorem conjugate_charpoly {G : Type} [Group G] (ρ : G →* GL (Fin 3) k)
    {a b : G} (conj : IsConj a b) :
    (ρ b).val.charpoly = (ρ a).val.charpoly := by
  obtain ⟨u,eq⟩ := isConj_iff.mp (ρ.map_isConj conj)
  rw [← eq,Units.val_mul,Units.val_mul,GeneralLinearGroup.coe_inv]
  exact charpoly_units_conj u _

variable (ι : L →+* ℚ_[p]) (j : AlgebraicClosure L →+* AlgebraicClosure ℚ_[p])
    (base : ∀ x : L, j (algebraMap L (AlgebraicClosure L) x) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (ι x))
    (ρ : J → Galois L →* GL (Fin 3) k) (place : J → I)

/-- The local comparison is used only for a single principal unit. -/
def matchesUnit (j : Ω →+* K) (ρ : J → Galois L →* GL (Fin 3) k)
    (place : J → I) (χ : (T) →* kˣ) (m : ℕ) : Prop :=
  ∀ w ∈ weilWild p, artin p w = stepUnit ℚ_[p] m (1 : ZMod p) →
  ∀ g : Galois L, (∀ x : Ω, j (g x) = w.val.1 (j x)) →
    ∀ i, ∃ c : kˣ, (ρ i g).val.charpoly =
      triple (fun r => c * χ (direction (t := p) ℚ_[p] m (place i) r 1))

variable [NumberField L] [Normal ℚ L] [Finite J] [CharP k ℓ]
local notation "Pl" => HeightOneSpectrum (𝓞 L)

include base in
theorem generic_prime (ne : ℓ ≠ p) (lc : ∀ i, IsLocallyConstant (ρ i))
    (χ : (T) →* kˣ) (m : ℕ) (dist : DistinctOnUnits χ (direction (t := p) ℚ_[p] m))
    (local_match : matchesUnit j ρ place χ m) (S : Set ℕ) (fin : S.Finite) :
    ∃ (v : Pl) (_ : Fact (below v).Prime), degreeOne v ∧ below v ∉ S ∧
      SplitAt L (below v) ∧ (below v : ZMod ℓ) = 1 ∧
      ∀ i, genericTriple (below v) (ρ i (frobeniusAt v)).val.charpoly := by
  obtain ⟨w,hw,unit⟩ := common_wild (p := p) m
  obtain ⟨g,v,hv,act,deg,out,split,one,h,conj,same⟩ :=
    wild_split_frobenius ι j base ne hw (fun i => ⇑(ρ i)) lc S fin
  refine ⟨v,hv,deg,out,split,one,fun i => ?_⟩
  obtain ⟨c,hc⟩ := local_match w hw unit g act i
  have q : (below v : k) = 1 := by
    simpa using congrArg (ZMod.castHom (dvd_refl ℓ) k) one
  rw [conjugate_charpoly (ρ i) conj,same i,hc]
  refine ⟨_,rfl,fun r s n => ?_⟩
  rw [q,one_mul]
  exact fun eq => dist _ _ _ n (mul_left_cancel (Units.ext eq))

end
end ACSP.Picard.Sim
