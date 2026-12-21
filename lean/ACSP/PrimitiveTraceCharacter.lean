import ACSP.UnitFourierSupport
import ACSP.ResidueCharacter

/-! # An additive character of conductor the integers at a finite place -/
namespace ACSP.OddDivision
open NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel ClassSet Picard
open WithZero FiniteIdeles IsLocalRing
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] [StarRing D] [Algebra (v.adicCompletion F) D]
    (C : QuaternionModel (v.adicCompletion F) D) {k : Type} [Field k]
local notation "K" => v.adicCompletion F
local notation "O" => v.adicCompletionIntegers F

def PrimitiveLocal (ψ : K →+ Additive kˣ) : Prop :=
  (∀ t ∈ O, ψ t = 0) ∧ ∃ a : K, Valued.v a = exp (1 : ℤ) ∧ ψ a ≠ 0

omit [NumberField F] in
theorem residue_character [CharZero k] [IsAlgClosed k] (R : Type) [Field R] [Finite R] :
    ∃ χ : R →+ Additive kˣ, χ 1 ≠ 0 := by
  let p := ringChar R
  have hp : p.Prime := CharP.char_is_prime R p
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Algebra (ZMod p) R := ZMod.algebra R p
  obtain ⟨l,hl⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff
    (ZMod p) (1 : R)).mp one_ne_zero)
  obtain ⟨χ,inj⟩ := faithful_residue p (Nat.cast_ne_zero (R := k) |>.mpr hp.ne_zero)
  exact ⟨χ.comp l.toAddMonoidHom,fun eq => hl (inj (eq.trans (map_zero χ).symm))⟩

theorem primitive_local [CharZero k] [IsAlgClosed k] :
    ∃ ψ : K →+ Additive kˣ, PrimitiveLocal (F := F) (v := v) ψ := by
  have := Finite.of_equiv _ (LocalHamilton.residueEquiv v).toEquiv
  obtain ⟨χ,nz⟩ := residue_character (k := k) (ResidueField O)
  obtain ⟨π,hπ⟩ := LocalGroups.Standard.exists_uniformizer v (F := F)
  let i : O →+ K := (AddMonoidHom.mulLeft π.inv).comp (O).subtype.toAddMonoidHom
  have inj : Function.Injective i := fun _ _ h =>
    Subtype.ext (mul_left_cancel₀ (Units.ne_zero π⁻¹) h)
  have := divisible_units k
  obtain ⟨φ,hφ⟩ := Module.Injective.out i.toIntLinearMap inj
    (χ.comp (residue (O)).toAddMonoidHom).toIntLinearMap
  have e (x : O) : φ (π.inv*x.val) = χ (residue (O) x) := hφ x
  refine ⟨φ.toAddMonoidHom,?_,π.inv,?_,?_⟩
  · intro t ht
    have int : π.val ∈ O := by
      change Valued.v π.val ≤ 1
      rw [hπ,← exp_zero (M := ℤ),exp_le_exp]
      decide
    let x : O := ⟨π.val*t,(O).toSubring.mul_mem int ht⟩
    have eq : π.inv * x.val = t := by
      change π.inv * (π.val*t) = t
      rw [← mul_assoc,π.inv_val,one_mul]
    have red := (LocalGroups.Norms.uniformizer_residue v π hπ x).mp (eq.symm ▸ ht)
    change φ t = 0
    rw [← eq,e,red,map_zero]
  · rw [Units.inv_eq_val_inv,Units.val_inv_eq_inv_val,map_inv₀,hπ,← exp_neg,neg_neg]
  · change φ π.inv ≠ 0
    simpa only [Subring.coe_one,mul_one,map_one] using
      (show φ (π.inv*(1:O).val) ≠ 0 by rw [e,map_one]; exact nz)

def traceCharacter (ψ : K →+ Additive kˣ) : D →+ Additive kˣ :=
  AddMonoidHom.mk' (fun x => ψ (reducedTrace C x)) (by
    intro a b
    have h := reducedTrace_sub C (a+b) b
    rw [add_sub_cancel_right,eq_sub_iff_add_eq] at h
    rw [← h,map_add])

theorem trace_boundary (odd : AwayFromTwo v) {ψ : K →+ Additive kˣ}
    (h : PrimitiveLocal (v := v) ψ) :
    ∃ z : D, Valued.v (C.nrd z) = exp (2 : ℤ) ∧ traceCharacter C ψ z ≠ 0 := by
  obtain ⟨_,a,ha,nz⟩ := h
  have two : Valued.v (2 : K) = 1 := by
    rw [← map_ofNat (algebraMap F K)]
    have eq := coe_val v ((data F).δ (Units.mk0 (2:F) two_ne_zero))
    rw [show val v _ = 1 from odd,WithZero.coe_one] at eq
    exact eq.symm
  let z := algebraMap K D (a/2)
  have t : reducedTrace C z = a := by
    apply (algebraMap K D).injective
    rw [reducedTrace_scalar]
    unfold z
    rw [C.star_scalar,← map_add]
    congr 1
    ring
  refine ⟨z,?_,?_⟩
  · unfold z
    rw [C.nrd_field,map_pow,map_div₀,ha,two,div_one,← exp_nsmul]
    rfl
  · change ψ (reducedTrace C z) ≠ 0
    rwa [t]

end
end ACSP.OddDivision
