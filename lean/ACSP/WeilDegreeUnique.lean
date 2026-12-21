import ACSP.ResiduePowers
import ACSP.WeilCompactOpen

/-! # An automorphism in the Weil group determines its degree uniquely -/
namespace ACSP.LocalInertia
open Filter Topology IsUltrametricDist FiniteIdeles
noncomputable section
attribute [local instance] ACSP.LocalInertia.closureNorm ACSP.LocalInertia.ultra
variable {p : ℕ} [Fact p.Prime]
local notation "Ω" => AlgebraicClosure ℚ_[p]
local notation "G" => Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])
local notation "D" => G × Multiplicative ℤ



open Hecke IsLocalRing

theorem realizes_one {a b : ℕ} (h : realizes p 1 a b) : a = b := by
  let K := ResidueField (integers Ω)
  have : IsAlgClosed K := residue_closed _
  have e : (Polynomial.X : Polynomial K) ^ (p^a) = Polynomial.X ^ (p^b) := by
    apply Polynomial.funext
    intro y
    obtain ⟨x,rfl⟩ := residue_surjective (R := integers Ω) y
    rw [Polynomial.eval_pow,Polynomial.eval_pow,Polynomial.eval_X,← map_pow,← map_pow]
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply small_residue
    change ‖x.val ^ (p^a) - x.val ^ (p^b)‖ < 1
    rw [norm_sub_rev]
    exact h x.val x.property
  have deg := congrArg Polynomial.natDegree e
  simp only [Polynomial.natDegree_X_pow] at deg
  exact (pow_right_strictMono₀ (Fact.out : p.Prime).one_lt).injective deg

def galoisProjection (p : ℕ) [Fact p.Prime] : weil p →* Galois ℚ_[p] :=
  (MonoidHom.fst (Galois ℚ_[p]) (Multiplicative ℤ)).comp (weil p).subtype

theorem galoisProjection_injective : Function.Injective (galoisProjection p) := by
  have ker (g : weil p) (h : galoisProjection p g = 1) : g = 1 := by
    change g.val.1 = 1 at h
    obtain ⟨a,b,deg,r⟩ := g.property
    rw [h] at r
    rw [realizes_one r,sub_self] at deg
    exact Subtype.ext (Prod.ext h (Multiplicative.toAdd.injective deg))
  intro x y eq
  exact mul_inv_eq_one.mp (ker (x * y⁻¹) (by rw [map_mul,map_inv,eq,mul_inv_cancel]))

end
end ACSP.LocalInertia

