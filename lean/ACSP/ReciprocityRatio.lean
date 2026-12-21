import ACSP.WildRatio
import ACSP.DiagonalLayer

/-!
# Reduction of the value supplied by local reciprocity

The only Galois comparison used here is the ratio of the two
characters on the image of 1+p. On the automorphic side take
the two inducing characters on the last principal layer. A common
twist disappears in the ratio.
-/
namespace ACSP.TwoLines
open OddDivision
noncomputable section
variable {P F K k : Type} [Field P] [Field F] [NormedField K] [IsUltrametricDist K]
    [Field k] {σ : order K →+* k} {ψ : F → kˣ} {φ : F → Kˣ}

omit [Field F] in
theorem reduce_ratio (red : ∀ x, ∃ a : order K, a.val = (φ x : K) ∧ σ a = (ψ x : k))
    {r : order K} {x : kˣ} (hx : σ r = x.val) {d : ℕ} {u v : F}
    (eq : r.val^d = (φ u).val / (φ v).val) :
    x^d = ψ u / ψ v := by
  obtain ⟨a,ha,ea⟩ := red u
  obtain ⟨b,hb,eb⟩ := red v
  have e : r^d*b = a := by
    apply Subtype.ext
    rw [Subring.coe_mul,Subring.coe_pow,ha,hb]
    exact (eq_div_iff (φ v).ne_zero).mp eq
  have ec := congrArg σ e
  rw [map_mul,map_pow,hx,ea,eb] at ec
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,Units.val_div_eq_div_val]
  exact (eq_div_iff (ψ v).ne_zero).mpr ec

def InducingRatio (p n : ℕ) (φ : F → Kˣ) (a b : F) (χ : Pˣ →* Kˣ) : Prop :=
  ∀ (s : Pˣ) (u : ℕ), s.val = 1 + (p:P)^(n+1)*(u:P) →
    χ s = φ (u • a) / φ (u • b)

def Corresponds (p : ℕ) (σ : order K →+* k) (χ : Pˣ →* Kˣ) (x : kˣ) : Prop :=
  ∃ (s : Pˣ) (r : order K), s.val = 1 + (p:P) ∧ r.val = (χ s).val ∧ σ r = x.val

theorem on_units {p n : ℕ} {a b : F} {x : kˣ} {χ : Pˣ →* Kˣ}
    (red : ∀ x, ∃ a : order K, a.val = (φ x : K) ∧ σ a = (ψ x : k))
    (param : InducingRatio p n φ a b χ)
    (comp : Corresponds p σ χ x) : OnUnits p n ψ a b x := by
  obtain ⟨s,r,hs,hr,hx⟩ := comp
  intro d u eq
  have val : (s^d).val = 1 + (p:P)^(n+1)*(u:P) := by
    rw [Units.val_pow_eq_pow_val,hs]
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow] using
      congrArg (fun a : ℕ => (a:P)) eq
  apply reduce_ratio red hx
  rw [hr,← Units.val_pow_eq_pow_val,← map_pow,param _ u val,Units.val_div_eq_div_val]

end
end ACSP.TwoLines
