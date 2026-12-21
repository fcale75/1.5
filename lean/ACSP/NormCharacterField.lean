import ACSP.NormFrobenius

/-! # The subfield cut out by a Dirichlet character -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

variable {L : Type} [Field L] [NumberField L] [Algebra K L]
local notation "Pr" => HeightOneSpectrum (𝓞 L)
open scoped Pointwise
attribute [local instance] Ideal.Quotient.field
open IsCyclotomicExtension IntermediateField
variable {p : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p} K L]
variable (irr : Irreducible (Polynomial.cyclotomic p K)) (χ : DirichletCharacter ℂ p)

def normKernel (L : Type) [Field L] [Algebra K L] [IsCyclotomicExtension {p} K L] :=
  (χ.toUnitHom.comp (autEquivPow L irr).toMonoidHom).ker

omit [NumberField K] [NumberField L] in
theorem normKernel_proper (ne : χ ≠ 1) :
    normKernel irr χ L ≠ ⊤ := by
  intro e
  apply ne
  apply MulChar.ext
  intro a
  rw [MulChar.one_apply_coe]
  obtain ⟨σ,rfl⟩ := (autEquivPow L irr).surjective a
  have h : σ ∈ normKernel irr χ L := e.symm ▸ Subgroup.mem_top _
  exact congrArg Units.val (MonoidHom.mem_ker.mp h)

theorem normField_degree (ne : χ ≠ 1) :
    1 < Module.finrank K (fixedField (normKernel irr χ L)) := by
  have pos : 0 < Module.finrank K (fixedField (normKernel irr χ L)) := Module.finrank_pos
  have ne₁ : Module.finrank K (fixedField (normKernel irr χ L)) ≠ 1 := by
    intro h
    apply normKernel_proper (L := L) irr χ ne
    rw [← fixingSubgroup_fixedField (normKernel irr χ L),
      IntermediateField.finrank_eq_one_iff.mp h,fixingSubgroup_bot]
  omega

omit [NumberField L] in
theorem fixed_degree (E : IntermediateField K L) [NumberField E]
    (v : Pl) (w : HeightOneSpectrum (𝓞 E)) [w.asIdeal.LiesOver v.asIdeal]
    (u : Pr) [u.asIdeal.LiesOver w.asIdeal]
    (σ : Gal(L/K)) (fix : σ ∈ E.fixingSubgroup)
    (hσ : ∀ x : 𝓞 L, Ideal.Quotient.mk u.asIdeal (σ • x) =
      Ideal.Quotient.mk u.asIdeal x ^ v.asIdeal.absNorm) :
    w.asIdeal.inertiaDeg (𝓞 K) = 1 := by
  apply degree_one_of_fixed v w
  intro x
  let y := algebraMap (𝓞 E) (𝓞 L) x
  have e : σ • y = y := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    exact fix x.val
  have eq := hσ y
  rw [e,← map_pow,Ideal.Quotient.eq] at eq
  rw [eq_comm,← map_pow,Ideal.Quotient.eq,Ideal.mem_of_liesOver u.asIdeal w.asIdeal,
    map_sub,map_pow]
  exact eq


variable [IsGalois K L]

theorem normField_split (v : Pl) (cp : v.asIdeal.absNorm.Coprime p)
    (one : χ (v.asIdeal.absNorm : ZMod p) = 1)
    (E : IntermediateField K L) [NumberField E] (he : E = fixedField (normKernel irr χ L))
    (w : HeightOneSpectrum (𝓞 E)) [w.asIdeal.LiesOver v.asIdeal] :
    w.asIdeal.inertiaDeg (𝓞 K) = 1 := by
  obtain ⟨Q,_,hQ,h⟩ := Ideal.exists_ideal_over_prime_of_isIntegral w.asIdeal
    (⊥ : Ideal (𝓞 L)) (by rw [Ideal.under_bot]; exact bot_le)
  have : Q.LiesOver w.asIdeal := (Ideal.liesOver_iff _ _).mpr h.symm
  let u : Pr := ⟨Q,hQ,Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩
  have : u.asIdeal.LiesOver w.asIdeal := inferInstanceAs (Q.LiesOver w.asIdeal)
  have : u.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.trans u.asIdeal w.asIdeal v.asIdeal
  obtain ⟨σ,hσ⟩ := lift_residue v u
  refine fixed_degree E v w u σ ?_ hσ
  have cop : u.asIdeal.absNorm.Coprime p := by
    rw [← Ideal.absNorm_pow_inertiaDeg v.asIdeal]
    exact cp.pow_left _
  rw [he,fixingSubgroup_fixedField]
  apply MonoidHom.mem_ker.mpr
  apply Units.ext
  change χ (autEquivPow L irr σ).val = 1
  rwa [residue_power irr v u cop σ hσ]
end
end ACSP.PrimeSeries
