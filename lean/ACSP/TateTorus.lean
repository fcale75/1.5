import ACSP.TateLevels
import ACSP.TorusRepresentatives

/-! # Conjugating the diagonal torus through the isogeny

Congruence modulo p on Λ alone does not imply congruence modulo p on
BΛ. On the prescribed pair the second coordinate is already divisible
by p, giving the extra factor of p that is needed.
-/
namespace ACSP.Arithmetic.Dihedral.Tate
open Sp RankOne
noncomputable section
variable {p : ℕ} [Fact p.Prime] {I : Type} [DecidableEq I]
    {b : Vec I (ZMod p) →ₗ[ZMod p] Vec I (ZMod p)} (T : Isogeny b) {i : I}

def scale (i : I) (u : ℤ_[p]ˣ) (z : Vec I ℤ_[p]) :=
  insertPair i z (u.val * z (.inl i)) (u.inv * z (.inr i))

theorem red_scale (i : I) (u : ℤ_[p]ˣ) (z : Vec I ℤ_[p]) :
    red (scale i u z) = scalePair i (reduceUnit u) (red z) := by
  ext j
  by_cases l : j = .inl i
  · subst j
    simp [red,scale,scalePair,insertPair,reduceUnit]
  by_cases r : j = .inr i
  · subst j
    simp [red,scale,scalePair,insertPair,reduceUnit]
  simp [red,scale,scalePair,insertPair,l,r]

omit [DecidableEq I] in
theorem Isogeny.congr {x y : Vec I ℤ_[p]} (z : Vec I ℤ_[p]) (hz : z ∈ T.B.range)
    (eq : T.B x - T.B y = (p : ℤ_[p]) • z) : red x = red y := by
  obtain ⟨v,rfl⟩ := hz
  rw [← map_sub,← map_smul] at eq
  have e := T.injective eq
  ext j
  have ej : x j - y j = (p : ℤ_[p]) * v j := congrFun e j
  change PadicInt.toZMod (x j) = PadicInt.toZMod (y j)
  rw [← sub_eq_zero,← map_sub,ej,map_mul,map_natCast,ZMod.natCast_self,zero_mul]

variable [Fintype I]

theorem Isogeny.stable (h : Aligned b i) (u : ℤ_[p]ˣ) (x : Vec I ℤ_[p]) :
    scale i u (T.B x) ∈ T.B.range :=
  T.replace h (LinearMap.mem_range_self T.B x) _ _
    (dvd_mul_of_dvd_right (T.second h (LinearMap.mem_range_self T.B x)) _)

theorem Isogeny.factor (h : Aligned b i) {u v : ℤ_[p]ˣ} (uv : reduceUnit u = reduceUnit v)
    (x : Vec I ℤ_[p]) {y z : Vec I ℤ_[p]}
    (ey : T.B y = scale i u (T.B x)) (ez : T.B z = scale i v (T.B x)) :
    red y = red z := by
  obtain ⟨a,ha⟩ := Picard.residue_divisible (u.val - v.val)
    (by rw [map_sub,sub_eq_zero]; exact congrArg Units.val uv)
  obtain ⟨c,hc⟩ := Picard.residue_divisible (u.inv - v.inv)
    (by rw [map_sub,sub_eq_zero]; exact congrArg Units.inv uv)
  have div := T.second h (LinearMap.mem_range_self T.B x)
  apply T.congr _ (T.replace h (T.B.range.zero_mem) (a * T.B x (.inl i))
    (c * T.B x (.inr i)) (dvd_mul_of_dvd_right div _))
  rw [ey,ez]
  ext j
  by_cases l : j = .inl i
  · subst j
    simp [scale,insertPair,← sub_mul,ha,mul_assoc]
  by_cases r : j = .inr i
  · subst j
    change (u⁻¹).val - (v⁻¹).val = _ at hc
    simp [scale,insertPair,← sub_mul,hc,mul_assoc]
  simp [scale,insertPair,l,r]

end
end ACSP.Arithmetic.Dihedral.Tate
