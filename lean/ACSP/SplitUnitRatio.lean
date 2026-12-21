import ACSP.PellUnit
import ACSP.EmbeddingUnits
import ACSP.SingleDenominator

/-!
# A norm-one element supported above one split place

Take a generator b of a power of the prime in the quadratic field.
The ratio b / star b is small at the chosen embedding. Outside its
restriction to the base field, its relative trace is integral.
-/
namespace ACSP.Arithmetic.Pell
open NumberField IsDedekindDomain Auxiliary EmbeddingPrime Hermitian
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero

theorem principal {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    ∃ (m : ℕ) (b : 𝓞 K), b ≠ 0 ∧ b ∈ v.asIdeal ∧ v.asIdeal^m = Ideal.span {b} := by
  let h := mem_nonZeroDivisors_of_ne_zero (show v.asIdeal ≠ 0 from v.ne_bot)
  let m := Nat.card (ClassGroup (𝓞 K))
  have pos : m ≠ 0 := Nat.card_pos.ne'
  have princ : (v.asIdeal^m).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff (pow_mem h m),← SubmonoidClass.mk_pow,map_pow]
    · exact pow_card_eq_one'
    · exact h
  obtain ⟨b,e⟩ := princ.principal
  have eq : v.asIdeal^m = Ideal.span {b} := e
  refine ⟨m,b,?_,Ideal.pow_le_self pos (show b ∈ v.asIdeal^m by rw [eq]; exact Ideal.subset_span rfl),eq⟩
  intro z
  exact pow_ne_zero m (show v.asIdeal ≠ 0 from v.ne_bot) (eq.trans (Ideal.span_singleton_eq_bot.mpr z))

variable {F : Type} [Field F] [NumberField F] {r : F} [Fact (∀ x : F, x^2 ≠ r + 0*x)]
    {p : ℕ} [Fact p.Prime]
local notation "E" => QuadraticAlgebra F r 0
local instance : NumberField E := NumberField.of_module_finite F E
local notation "Pl" => HeightOneSpectrum (𝓞 F)

theorem unit_ratio (σ : F →+* ℚ_[p]) (φ : E →+* ℚ_[p])
    (ext : ∀ x, φ (algebraMap F E x) = σ x) :
    ∃ u : E, u * star u = 1 ∧ ‖φ u‖ < 1 ∧
      ∀ w : Pl, w ≠ EmbeddingPrime.place σ → algebraMap F (w.adicCompletion F) (u.re + u.re) ∈
        w.adicCompletionIntegers F := by
  let ψ := φ.comp (starRingAut (R := E)).toRingHom
  have ne : ψ ≠ φ := by
    intro h
    let y : E := ⟨0,1⟩
    have e : star y = y := φ.injective (DFunLike.congr_fun h y)
    have bad : (-1:F) = 1 := congrArg QuadraticAlgebra.im e
    norm_num at bad
  obtain ⟨m,b,nb,hb,id⟩ := principal (EmbeddingPrime.place φ)
  have nψ : b ∉ (EmbeddingPrime.place ψ).asIdeal := by
    intro bad
    have le : (EmbeddingPrime.place φ).asIdeal ≤ (EmbeddingPrime.place ψ).asIdeal := by
      intro x hx
      apply (EmbeddingPrime.place ψ).isPrime.mem_of_pow_mem m
      exact ((Ideal.span_singleton_le_iff_mem _).mpr bad)
        (show x^m ∈ Ideal.span {b} by rw [← id]; exact Ideal.pow_mem_pow hx m)
    exact distinct ne (HeightOneSpectrum.ext
      ((EmbeddingPrime.place φ).isMaximal.eq_of_le (EmbeddingPrime.place ψ).isPrime.ne_top le).symm)
  let x : E := b
  have nx : x ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mpr nb
  have st : star x ≠ 0 := star_ne_zero.mpr nx
  let u := x / star x
  refine ⟨u,?_,?_,?_⟩
  · unfold u
    rw [star_div₀,star_star]
    field_simp
  · have big : ‖φ (star x)‖ = 1 := unit ψ b nψ
    rw [show u = x / star x from rfl,map_div₀,norm_div,big,div_one]
    exact (mem φ b).mp hb
  intro w nw
  obtain ⟨z,_,hz,away⟩ := SplitApprox.prime_power (EmbeddingPrime.place σ)
  have hz' : algebraMap (𝓞 F) (𝓞 E) z ∈ (EmbeddingPrime.place φ).asIdeal := by
    rw [show (EmbeddingPrime.place φ).asIdeal = ideal φ from rfl,mem,← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply (𝓞 F) F E,ext]
    exact (mem σ z).mp hz
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp
    (show (algebraMap (𝓞 F) (𝓞 E) z)^m ∈ Ideal.span {b} by
      rw [← id]; exact Ideal.pow_mem_pow hz' m)
  have eq : algebraMap F E ((z:F)^m) = x * (c:E) := by
    have t := congrArg (algebraMap (𝓞 E) E) hc
    rw [map_pow,← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply (𝓞 F) F E,map_mul] at t
    rw [map_pow]
    exact t
  have real (t : F) : star (algebraMap F E t) = algebraMap F E t := by ext <;> simp
  have scaled : IsIntegral ℤ (algebraMap F E ((z:F)^m) * u) := by
    have e := congrArg star eq
    rw [real,star_mul] at e
    rw [e,show u = x / star x from rfl,show star (c:E)*star x*(x / star x) =
      star (c:E)*x by field_simp]
    exact (conjugate_integral c.property).mul b.property
  have tr := trace scaled
  have val : IsIntegral ℤ ((z:F)^m * (u.re + u.re)) := by
    simpa [mul_add,-map_pow] using tr
  let a : 𝓞 F := ⟨_,val⟩
  let f := algebraMap F (w.adicCompletion F)
  have lt : 1 ≤ ‖f (z:F)‖ :=
    le_of_not_gt (fun h => away w nw ((FinitePlace.norm_lt_one_iff_mem F w z).mp h))
  have hi : ‖f ((z:F)^m * (u.re + u.re))‖ ≤ 1 :=
    Valued.toNormedField.norm_le_one_iff.mpr (HeightOneSpectrum.coe_algebraMap_mem (𝓞 F) F w a)
  rw [map_mul,norm_mul,map_pow,norm_pow] at hi
  exact Valued.toNormedField.norm_le_one_iff.mp
    ((le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ lt)).trans hi)

end
end ACSP.Arithmetic.Pell
