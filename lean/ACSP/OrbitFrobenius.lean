import ACSP.OrbitTuples
import ACSP.InertiaReduction

/-! # Lifting the power map of the residue field to the absolute Galois group -/
namespace ACSP.LocalInertia
open OddDivision Filter Topology Arithmetic.FiniteIsometries.AtOdd
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
local notation "Ω" => AlgebraicClosure K
local notation "G" => Gal(AlgebraicClosure K/K)
attribute [local instance] LocalInertia.closureNorm LocalInertia.ultra
local notation "A" => order Ω
local notation "m" => smallIdeal Ω
local notation "π" => Ideal.Quotient.mk m


theorem power_map {k L : Type} [Field k] [Finite k] [Field L] (e : k →+* L) :
    ∃ f : L →+* L, ∀ x, f x = x ^ Nat.card k := by
  let := Fintype.ofFinite k
  obtain ⟨p,h⟩ := CharP.exists k
  obtain ⟨n,hp,eq⟩ := FiniteField.card k p
  have := CharP.of_ringHom_of_ne_zero e p hp.ne_zero
  have : ExpChar L p := .prime hp
  exact ⟨iterateFrobenius L p n,fun x => by
    rw [iterateFrobenius_def,Nat.card_eq_fintype_card,eq]⟩

def integral_action (g : G) : A →+* A :=
  (g.toRingEquiv.toRingHom.comp (order Ω).subtype).codRestrict (order Ω)
    fun x => by
      change ‖g x.val‖ ≤ 1
      rw [norm_act]
      exact x.property

theorem exists_power [CharZero K] {k : Type} [Field k] [Finite k] (e : k →+* (A ⧸ m))
    (base : ∀ x : A, ∀ b : K, algebraMap K Ω b = x.val → π x ∈ Set.range e) :
    ∃ g : G, ∀ x : Ω, ‖x‖ ≤ 1 → ‖g x - x ^ Nat.card k‖ < 1 := by
  have : (smallIdeal Ω).IsMaximal := maximal_small _
  let := Ideal.Quotient.field (smallIdeal Ω)
  obtain ⟨f,power⟩ := power_map e
  have fixed (x : A) (h : ∀ g : G, integral_action g x = x) : π x = f (π x) := by
    obtain ⟨b,hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) x.val).mpr
      (fun g => congrArg Subtype.val (h g))
    obtain ⟨z,hz⟩ := base x b hb
    let := Fintype.ofFinite k
    rw [power,← hz,← map_pow,Nat.card_eq_fintype_card,FiniteField.pow_card]
  have lc (x : A) : IsLocallyConstant (fun g : G => integral_action g x) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    exact fun g => (near_action g x.val).mono fun _ eq => Subtype.ext eq
  obtain ⟨g,hg⟩ := OrbitReduction.simultaneous (integral_action (K := K))
    (fun _ => rfl) (fun _ _ _ => rfl) lc π (f.comp π) fixed
  refine ⟨g,fun x hx => ?_⟩
  let y : A := ⟨x,hx⟩
  have eq := hg y
  rw [RingHom.comp_apply,power,← map_pow] at eq
  exact Ideal.Quotient.eq.mp eq

end
end ACSP.LocalInertia
