import ACSP.HurwitzTraceKernel

/-! # Reading principal congruences on the integral symplectic matrices -/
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
open Sp ACSP.Hurwitz.Integral
variable {p : ℕ} [Fact p.Prime] (e : ℚ_[p] ≃+* v.adicCompletion ℚ)
    (ct : Continuous e) (ct' : Continuous e.symm)
    (c : HamiltonSplit.Integral hamilton v)
variable (odd : (2 : 𝓞 ℚ) ∉ v.asIdeal)
local notation "i₀" => oddPlace v e ct ct' c
local notation "h₀" => odd_standard v e ct ct' c odd
open Sp.Parameter.Depth
local notation "f₀" => e.toRingHom.comp (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p])

include ct ct' in
theorem entry_congruence (n : ℕ) (x : ℤ_[p]) :
    (∃ y ∈ (Oᵥ).toSubring, (f₀) x = (p : Kᵥ)^n * y) ↔ (p : ℤ_[p])^n ∣ x := by
  have inj : Function.Injective (f₀) := e.injective.comp Subtype.val_injective
  constructor
  · rintro ⟨y,hy,h⟩
    have t : ‖e.symm y‖ ≤ 1 :=
      (carries_integers v e ct ct' _).mp (by rw [e.apply_symm_apply]; exact hy)
    let a : ℤ_[p] := ⟨e.symm y,t⟩
    have eq : (f₀) a = y := e.apply_symm_apply y
    refine ⟨a,inj ?_⟩
    rw [h,map_mul,map_pow,map_natCast,eq]
  rintro ⟨y,rfl⟩
  exact ⟨(f₀) y,(carries_integers v e ct ct' _).mpr (PadicInt.norm_le_one y),
    by rw [map_mul,map_pow,map_natCast]⟩

theorem principal_entries (n : ℕ) (a : CompactSp p) :
    Principal (Oᵥ).toSubring ((p : Kᵥ)^n) (fieldSp e ct ct' (embed p a)) ↔
      ∀ i j, (p : ℤ_[p])^n ∣ (a.val-1) i j := by
  have eq : (fieldSp e ct ct' (embed p a)).val - 1 = (f₀).mapMatrix (a.val-1) := by
    rw [map_sub,map_one]
    rfl
  unfold Principal
  rw [eq]
  exact forall_congr' fun _ => forall_congr' fun _ => entry_congruence v e ct ct' n _

theorem principal_reduction (a : CompactSp p) :
    Principal (Oᵥ).toSubring ((p : Kᵥ)^1) (fieldSp e ct ct' (embed p a)) ↔
      reduce p a = 1 := by
  rw [principal_entries]
  simp only [pow_one,← Ideal.mem_span_singleton,← PadicInt.maximalIdeal_eq_span_p,
    ← PadicInt.ker_toZMod,RingHom.mem_ker]
  have h : PadicInt.toZMod.mapMatrix (a.val - 1) = (reduce p a).val - 1 := by
    rw [map_sub,map_one]
    rfl
  constructor
  · intro d
    have z : PadicInt.toZMod.mapMatrix (a.val - 1) = 0 := Matrix.ext d
    exact Subtype.ext (sub_eq_zero.mp (h.symm.trans z))
  intro d i j
  have z : PadicInt.toZMod.mapMatrix (a.val - 1) = 0 := by rw [h,d]; exact sub_self _
  exact congrArg (fun b : Matrix _ _ (ZMod p) => b i j) z

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
