import ACSP.LatticeTranslation

/-! # Periodicity of the norm coefficient away from sign changes -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

open scoped nonZeroDivisors
local notation "A₀" => (Ideal (𝓞 K))⁰

theorem norm_congruent {m : ℕ} (x y : 𝓞 K) (div : (m : 𝓞 K) ∣ y) :
    Algebra.norm ℤ (x+y) ≡ Algebra.norm ℤ x [ZMOD (m : ℤ)] := by
  obtain ⟨z,rfl⟩ := div
  let b := Module.Free.chooseBasis ℤ (𝓞 K)
  let r := Int.castRingHom (ZMod m)
  rw [Algebra.norm_eq_matrix_det b,Algebra.norm_eq_matrix_det b,
    ← ZMod.intCast_eq_intCast_iff]
  change r _ = r _
  rw [RingHom.map_det,RingHom.map_det,map_add,map_mul,map_natCast,
    map_add,map_mul,map_natCast]
  have zm {ι : Type} [DecidableEq ι] : (m : Matrix ι ι (ZMod m)) = 0 := by
    ext i j
    simp [Matrix.natCast_apply]
  rw [zm,zero_mul,add_zero]

theorem abs_congruent {m : ℕ} {a b : ℤ} (eq : a ≡ b [ZMOD (m : ℤ)])
    (sign : |a-b| < |a|) : a.natAbs ≡ b.natAbs [MOD m] := by
  rw [← Int.natCast_modEq_iff,Int.natCast_natAbs,Int.natCast_natAbs]
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h] at sign
    have pos : 0 ≤ b := by linarith [(abs_lt.mp sign).2]
    rwa [abs_of_nonneg h,abs_of_nonneg pos]
  rw [abs_of_nonpos h] at sign
  have neg : b ≤ 0 := by linarith [(abs_lt.mp sign).1]
  rw [abs_of_nonpos h,abs_of_nonpos neg]
  exact eq.neg

theorem period_mem (A : A₀) {p : ℕ} {y : 𝓞 K}
    (div : ((A.val.absNorm*p : ℕ) : 𝓞 K) ∣ y) : y ∈ A.val := by
  obtain ⟨z,rfl⟩ := div
  rw [Nat.cast_mul]
  exact A.val.mul_mem_right _ (A.val.mul_mem_right _ A.val.absNorm_mem)

theorem idealOf_congruent (A : A₀) {p : ℕ} {x y : 𝓞 K} (hx : x ∈ A.val)
    (div : ((A.val.absNorm*p : ℕ) : 𝓞 K) ∣ y)
    (sign : |Algebra.norm ℤ (x+y) - Algebra.norm ℤ x| < |Algebra.norm ℤ (x+y)|) :
    ((idealOf A (x+y)).absNorm : ZMod p) = ((idealOf A x).absNorm : ZMod p) := by
  have c := abs_congruent (norm_congruent x y div) sign
  rw [← idealOf_norm A (A.val.add_mem hx (period_mem A div)),← idealOf_norm A hx] at c
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (Nat.ModEq.mul_left_cancel' (Ideal.absNorm_pos_of_nonZeroDivisors A).ne' c)

theorem normChar_period (A : A₀) {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    {x y : 𝓞 K} (div : ((A.val.absNorm*p : ℕ) : 𝓞 K) ∣ y)
    (sign : |Algebra.norm ℤ (x+y) - Algebra.norm ℤ x| < |Algebra.norm ℤ (x+y)|) :
    normChar K χ (idealOf A (x+y)) = normChar K χ (idealOf A x) := by
  by_cases hx : x ∈ A.val
  · have e := idealOf_congruent A hx div sign
    unfold normChar
    split
    · simp
    exact congrArg χ e
  have hy : x+y ∉ A.val := fun h => hx (by simpa using A.val.sub_mem h (period_mem A div))
  rw [idealOf,dite_eq_right hy,idealOf,dite_eq_right hx]

end
end ACSP.PrimeSeries
