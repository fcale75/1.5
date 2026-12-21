import ACSP.MilnorHilbert

/-! # The unramified splitting and local regularity of symbol evaluations -/
namespace ACSP.Milnor
noncomputable section
variable {K L : Type} [Field K] [Field L]

open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles TwoLines
open Kernel Kubota Filter Topology TopologicalSpace
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" v:max => HeightOneSpectrum.adicCompletion F v

def integralSymbols (v : Pl) : AddSubgroup (KTwo (Kᵥ v)) :=
  AddSubgroup.closure {z | ∃ a b : (Kᵥ v)ˣ, ‖a.val‖ = 1 ∧ ‖b.val‖ = 1 ∧ z = symbol a b}

theorem unit_pair {v : Pl} (two : ‖(2 : Kᵥ v)‖ = 1) {a b : (Kᵥ v)ˣ}
    (ha : ‖a.val‖ = 1) (hb : ‖b.val‖ = 1) : pair a b = 1 := by
  have mem {x : Kᵥ v} (h : ‖x‖ = 1) : x ∈ v.adicCompletionIntegers F :=
    Valued.toNormedField.norm_le_one_iff.mp h.le
  have inv {x : Kᵥ v} (h : ‖x‖ = 1) : x⁻¹ ∈ v.adicCompletionIntegers F :=
    mem (by rw [norm_inv,h,inv_one])
  obtain ⟨u,_,w,_,e⟩ := Arithmetic.FiniteQuaternions.root_pair v
    (mem ha) (mem hb) (inv ha) (inv hb) (inv two) a.ne_zero b.ne_zero
  exact (pair_one _ _).mpr ⟨u,w,e⟩

theorem integral_kernel :
    ∀ᶠ v : Pl in cofinite, integralSymbols v ≤ (hilbert (Kᵥ v)).ker := by
  filter_upwards [QuadraticForms.good_norm_places (F := F) one_ne_zero] with v h
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨a,b,ha,hb,rfl⟩
  exact AddMonoidHom.mem_ker.mpr (by rw [hilbert_symbol,unit_pair h.1 ha hb,angle_one])

section
variable {P : Type} [NontriviallyNormedField P] [CharZero P] [CompleteSpace P]
    [Bilinear P] {X : Type} [TopologicalSpace X]

/-- Locally a sum of symbols in continuous invertible functions. -/
def localSymbols (c : X → KTwo P) : Prop :=
  ∀ x, ∃ (n : ℕ) (a b : Fin n → X → Pˣ),
    (∀ i, ContinuousAt (a i) x) ∧ (∀ i, ContinuousAt (b i) x) ∧
      ∀ᶠ y in 𝓝 x, c y = ∑ i, symbol (a i y) (b i y)

set_option maxHeartbeats 800000 in
theorem continuous_symbol_eval {c : X → KTwo P} (h : localSymbols c) :
    Continuous (fun x => hilbert P (c x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨n,a,b,ha,hb,e⟩ := h x
  have m (i : Fin n) : ContinuousAt (fun y => angle (pair (a i y) (b i y))) x :=
    (angle_continuous (K := P)).continuousAt.comp (f := fun y => (a i y,b i y)) ((ha i).prodMk_nhds (hb i))
  have t : ContinuousAt (fun y => ∑ i, angle (pair (a i y) (b i y))) x :=
    by
      classical
      generalize (Finset.univ : Finset (Fin n)) = s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuousAt_const
      | insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact (m i).add ih
  apply t.congr
  filter_upwards [e] with y hy
  simp only [hy,map_sum,hilbert_symbol]

end

end
end ACSP.Milnor
