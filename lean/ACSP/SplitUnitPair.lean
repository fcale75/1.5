import ACSP.TwoUnitIndex
import ACSP.QuadraticReciprocity
import ACSP.SUnitSquareOrder

/-! # Two units supported above 2 in the quadratic field

A generator of a power of one prime and its conjugate give two
relations of uniformly bounded index at the two degree-one places.
-/
namespace ACSP.TwoLines
open NumberField IsDedekindDomain HeightOneSpectrum Auxiliary Arithmetic FiniteIdeles
open SquareClasses PrimeGenerator
noncomputable section

theorem Quadratic.involution {F : Type} [Field F] [NumberField F]
    {ε : Quadratic (Galois F)} {g : Galois F} (outside : ε g ≠ 1)
    {σ : IntermediateField.fixedField ε.ker ≃+* IntermediateField.fixedField ε.ker}
    (act : ∀ x, (σ x).val = g x.val) : Function.Involutive σ := by
  intro x
  apply Subtype.ext
  rw [act,act,← AlgEquiv.mul_apply]
  exact (IntermediateField.mem_fixedField_iff _ _).mp x.property (g*g)
    (by rw [MonoidHom.mem_ker,map_mul]; exact quadratic_mul outside outside)

variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
local notation "Pl" => HeightOneSpectrum (𝓞 E)
local notation "ι" => algebraMap (𝓞 E) E
local notation "U" => ℤ_[p]ˣ
namespace SplitPlaces
variable (P : SplitPlaces E p)

theorem conjugate_twice (inv : Function.Involutive P.σ) (q : Pl) :
    conjugatePrime P.σ (conjugatePrime P.σ q) = q := by
  apply HeightOneSpectrum.ext
  ext x
  change RingOfIntegers.mapRingEquiv P.σ (RingOfIntegers.mapRingEquiv P.σ x) ∈ q.asIdeal ↔ _
  rw [show RingOfIntegers.mapRingEquiv P.σ (RingOfIntegers.mapRingEquiv P.σ x) = x from
    Subtype.ext (inv _)]

/-- The subgroup of units allowing denominators and zeros at the two split primes above 2. -/
abbrev pairUnits := sUnits ({P.v,P.v'} : Set Pl)

/-- The pair of p-adic unit values of a global element. -/
def values (a : Eˣ) (u w : U) : Prop :=
  (u.val : ℚ_[p]) = P.φ a.val ∧ (w.val : ℚ_[p]) = P.φ (P.σ a.val)

set_option maxHeartbeats 620000 in
theorem two_generators (odd : p ≠ 2) (inv : Function.Involutive P.σ) (n : ℕ) (pos : 0 < n) :
    ∃ (a b : P.pairUnits) (u w : U),
      P.values a.val u w ∧ P.values b.val w u ∧ (u*w)^n ≠ 1 ∧ (u/w)^n ≠ 1 := by
  obtain ⟨z,nz,mem,away⟩ := SplitApprox.prime_power P.v
  let a := Units.mk0 ((ι) z) ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mpr nz)
  let b := P.conjugate a
  have nonunit : P.v.valuation E a.val < 1 :=
    (P.v.valuation_lt_one_iff_mem (K := E) z).mpr mem
  have unit (q : Pl) (h : q ≠ P.v') : q.valuation E b.val = 1 := by
    have ne : conjugatePrime P.σ q ≠ P.v := by
      intro eq
      exact h ((P.conjugate_twice inv q).symm.trans (congrArg (conjugatePrime P.σ) eq))
    exact (q.valuation_eq_one_iff_notMem (K := E)
      (r := RingOfIntegers.mapRingEquiv P.σ z)).mpr (away _ ne)
  have au : a ∈ P.pairUnits := by
    intro q h
    apply WithZero.coe_injective
    rw [valuationOfNeZero_eq,WithZero.coe_one]
    exact (q.valuation_eq_one_iff_notMem (K := E)).mpr
      (away _ (fun e => h (Set.mem_insert_iff.mpr (.inl e))))
  have bu : b ∈ P.pairUnits := by
    intro q h
    apply WithZero.coe_injective
    rw [valuationOfNeZero_eq,WithZero.coe_one]
    exact unit q (fun e => h (Set.mem_insert_iff.mpr (.inr e)))
  have atp (ψ : E →+* ℚ_[p]) : ∃ u : U, (u.val : ℚ_[p]) = ψ a.val :=
    unit_at ψ z (away _ (EmbeddingPrime.away ψ (by simpa using P.two) odd))
  obtain ⟨u,hu⟩ := atp P.φ
  obtain ⟨w,hw⟩ := atp (P.φ.comp P.σ.toRingHom)
  change (w.val : ℚ_[p]) = P.φ (P.σ a.val) at hw
  have ub := unit P.v P.moved.symm
  have nt (c : E) (h : P.v.valuation E c < 1) (x : U)
      (e : (x.val : ℚ_[p]) = P.φ c) : x^n ≠ 1 := by
    intro bad
    have eq := congrArg (fun y : U => (y.val : ℚ_[p])) bad
    simp only [Units.val_pow_eq_pow_val,PadicInt.coe_pow,e,← map_pow,
      Units.val_one,PadicInt.coe_one] at eq
    have id := P.φ.injective (eq.trans (map_one P.φ).symm)
    have lt := pow_lt_one₀ (show 0 ≤ P.v.valuation E c from zero_le) h
      pos.ne'
    rw [← map_pow,id,map_one] at lt
    exact lt_irrefl _ lt
  refine ⟨⟨a,au⟩,⟨b,bu⟩,u,w,⟨hu,hw⟩,⟨hw,?_⟩,?_,?_⟩
  · change (u.val : ℚ_[p]) = P.φ (P.σ (P.σ a.val))
    rw [inv a.val,hu]
  · apply nt (a.val*b.val) (by rw [map_mul,ub,mul_one]; exact nonunit)
    rw [Units.val_mul,PadicInt.coe_mul,hu,hw,map_mul]
    rfl
  · apply nt (a.val/b.val) (by rw [map_div₀,ub,div_one]; exact nonunit)
    rw [div_eq_mul_inv,Units.val_mul,PadicInt.coe_mul,hu,map_div₀,div_eq_mul_inv]
    have eq : ((w⁻¹).val : ℚ_[p]) = (P.φ (P.σ a.val))⁻¹ := by
      rw [← hw,← inv_eq_of_mul_eq_one_right
        (show (w.val : ℚ_[p]) * ((w⁻¹).val : ℚ_[p]) = 1 by rw [← PadicInt.coe_mul]; simp)]
    rw [eq]
    rfl

theorem unit_pair_index (odd : p ≠ 2) (inv : Function.Involutive P.σ) :
    ∃ N : ℕ, ∀ H : Subgroup (U × U), IsOpen (H : Set (U × U)) →
      (∀ a : P.pairUnits, ∀ u w, P.values a.val u w → (u,w) ∈ H) → H.index ≤ N := by
  obtain ⟨a,b,u,w,ha,hb,plus,minus⟩ := P.two_generators odd inv (p-1) (Nat.sub_pos_of_lt hp.out.one_lt)
  obtain ⟨N,h⟩ := LocalUnits.pair_index odd u w plus minus
  exact ⟨N,fun H op all => h H op (all a _ _ ha) (all b _ _ hb)⟩

end SplitPlaces
end
end ACSP.TwoLines
