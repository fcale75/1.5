import ACSP.HurwitzOddChart

/-! # Detecting divisibility in the Hurwitz order in one completion -/
namespace ACSP.Hurwitz.Arithmetic.LocalOrder
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain HeightOneSpectrum
open ACSP.Arithmetic Topology Filter
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable (v : HeightOneSpectrum (𝓞 ℚ))
local notation "Kᵥ" => v.adicCompletion ℚ
local notation "Oᵥ" => v.adicCompletionIntegers ℚ
local notation "Dᵥ" => hamilton.completed v
local notation "ι" => scalarMap v
open FiniteIsometries
local notation "F₀" => factors hamilton signature
local notation "L₀" => groups hamilton signature
local notation "δ₀" => diagonal hamilton signature
local notation "G₀" => Form.group (hamilton.hermitian signature)
variable {p : ℕ} [Fact p.Prime] (e : ℚ_[p] ≃+* v.adicCompletion ℚ)

def digitMap : Dᵥ ≃ₜ (Fin 4 → Kᵥ) :=
  (changeBasis v).trans (IntegralCoefficients.homeo hamilton v)

def small : Set Dᵥ :=
  {x | ∀ j, ‖e.symm (digitMap v x j)‖ < 1}

theorem small_open (ct : Continuous e.symm) : IsOpen (small v e) := by
  unfold small
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt (ct.comp ((continuous_apply j).comp (digitMap v).continuous)).norm continuous_const

theorem small_zero : (0 : Dᵥ) ∈ small v e := by
  have t : digitMap v 0 = 0 := by
    change IntegralCoefficients.homeo _ _ (transform _ _ 0) = _
    rw [map_zero]
    exact map_zero (QuaternionAlgebra.linearEquivTuple _ _ _)
  intro j
  rw [t,Pi.zero_apply,map_zero,_root_.norm_zero]
  exact zero_lt_one

theorem digit_coord (a b c d : ℤ) :
    digitMap v (hamilton.toLocal (ι) (coord a b c d)) = ![(a : Kᵥ),b,c,d] := by
  have t : hamilton.toLocal (ι) (coord a b c d) =
      vector (ι hamilton.a) (ι hamilton.b) a b c d := by
    apply QuaternionAlgebra.ext
    · change ι ((a : ℚ) + d/2) = (a : Kᵥ) + d/2
      rw [map_add,map_div₀,map_intCast,map_intCast,map_ofNat]
    · change ι ((b : ℚ) + d/2) = (b : Kᵥ) + d/2
      rw [map_add,map_div₀,map_intCast,map_intCast,map_ofNat]
    · change ι ((c : ℚ) + d/2) = (c : Kᵥ) + d/2
      rw [map_add,map_div₀,map_intCast,map_intCast,map_ofNat]
    · change ι ((d : ℚ)/2) = (d : Kᵥ)/2
      rw [map_div₀,map_intCast,map_ofNat]
  rw [t]
  let w : Dᵥ := ⟨a,b,c,d⟩
  change IntegralCoefficients.homeo hamilton v
    (transform _ _ ((transform _ _).symm w)) = _
  rw [LinearEquiv.apply_symm_apply]
  funext j
  fin_cases j <;> rfl

theorem small_divides {x : Q} (hx : x ∈ order)
    (h : hamilton.toLocal (ι) x ∈ small v e) :
    ∃ y ∈ order, x = (p : Q) * y := by
  obtain ⟨a,b,c,d,rfl⟩ := hx
  have z (i : Fin 4) : (p : ℤ) ∣ ![a,b,c,d] i := by
    have s := h i
    rw [digit_coord] at s
    apply Padic.norm_intCast_lt_one_iff.mp
    fin_cases i <;> simpa using s
  obtain ⟨r,hr⟩ := z 0
  obtain ⟨s,hs⟩ := z 1
  obtain ⟨t,ht⟩ := z 2
  obtain ⟨u,hu⟩ := z 3
  change a = _ at hr
  change b = _ at hs
  change c = _ at ht
  change d = _ at hu
  refine ⟨coord r s t u,⟨r,s,t,u,rfl⟩,?_⟩
  rw [hr,hs,ht,hu]
  apply Quaternion.ext <;> simp [coord] <;> ring

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
