import ACSP.DivisionResidueBox

/-! # Volume under multiplication by a central uniformizer -/
namespace ACSP.OddDivision
open MeasureTheory NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel
open WithZero IsLocalRing
open scoped Pointwise NNReal ENNReal
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {A : Type} [NormedDivisionRing A] [StarRing A] [Algebra (v.adicCompletion F) A]
    (C : QuaternionModel (v.adicCompletion F) A)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "kᵥ" => ResidueField (v.adicCompletionIntegers F)
local notation "qv" => v.asIdeal.absNorm
local notation "scalar" => Units.map (RingHom.toMonoidHom (algebraMap (v.adicCompletion F) A))
variable (norm : ∀ x, ‖x‖ = C.absolute x)
    [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [μ.IsAddHaarMeasure] [ProperSpace A]

include norm in
omit [MeasurableSpace A] [BorelSpace A] [ProperSpace A] in
theorem orderBox_topology : IsOpen (orderBox C) ∧ IsCompact (orderBox C) := by
  let : NormedSpace Kᵥ A := {
    norm_smul_le := by
      intro a x
      rw [Algebra.smul_def,norm_mul,norm (algebraMap Kᵥ A a),C.absolute_scalar] }
  let : FiniteDimensional Kᵥ A := Module.Finite.equiv C.vector
  have ct : Continuous C.vector.symm := C.vector.symm.toLinearMap.continuous_of_finiteDimensional
  constructor
  · have op : IsOpen (Oᵥ : Set Kᵥ) := Valued.isOpen_integer _
    unfold orderBox
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => op.preimage ((continuous_apply i).comp ct)
  let U := {x : Fin 4 → Kᵥ | ∀ i, x i ∈ Oᵥ}
  have cp : IsCompact U := isCompact_pi_infinite fun _ =>
    isCompact_iff_compactSpace.mpr (FiniteIdeles.local_compact v)
  have e : orderBox C = C.vector '' U := by
    ext x
    rw [LinearEquiv.image_eq_preimage_symm]
    rfl
  rw [e]
  exact cp.image C.vector.toLinearMap.continuous_of_finiteDimensional

include norm in
omit [ProperSpace A] in
theorem volume_split (π : Kᵥˣ) (hp : Valued.v π.val = exp (-1 : ℤ)) :
    μ (orderBox C) = (qv : ℝ≥0∞)^4 * μ ((scalar π) • orderBox C) := by
  have fin := Finite.of_equiv _ (LocalHamilton.residueEquiv v).toEquiv
  let _ := Fintype.ofFinite kᵥ
  have cp := (orderBox_topology C norm).2
  have hs (z : Fin 4 → kᵥ) : MeasurableSet (residueBox C z) ∧
      μ (residueBox C z) = μ ((scalar π) • orderBox C) := by
    obtain ⟨a,ha⟩ := residueBox_shift C z
    rw [ha,residueBox_zero C π hp]
    constructor
    · exact (cp.smul (scalar π)).measurableSet.preimage (measurable_id.sub_const a)
    simp only [sub_eq_add_neg,add_comm _ (-a),measure_preimage_add]
  conv_lhs => rw [orderBox_union C]
  rw [measure_iUnion (residueBox_disjoint C) (fun z => (hs z).1),tsum_fintype]
  simp only [fun z => (hs z).2,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card,Nat.card_fun,LocalHamilton.residue_card,
    Nat.card_eq_fintype_card,Fintype.card_fin,Nat.cast_pow]

end
end ACSP.OddDivision
