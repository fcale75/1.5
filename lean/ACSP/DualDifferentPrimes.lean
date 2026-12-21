import ACSP.DualTateTest

/-! # Orthogonality at distinct rational primes -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Module Topology NumberField IsDedekindDomain Filter Inversion Sp Sp.Parameter Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F I J k X Y H V : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I]
    [Field k] [CharP k 2] [IsAlgClosed k] [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup H] [AddCommGroup V] {B : TatePower F I k J}


namespace OddPlace

omit [DecidableEq I] in
theorem clear_vector (v : OddPlace F) (x : Vec I (FieldAt v)) :
    ∃ m : ℕ, (v.p^m : ℕ) • x ∈ standardGroup v := by
  have lim : Tendsto (fun n : ℕ => (v.p : FieldAt v)^n • x) atTop (𝓝 0) := by
    simpa only [zero_smul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one v.decay).smul_const x
  obtain ⟨m,hm⟩ := (lim.eventually ((standard_open v).mem_nhds (standardGroup v).zero_mem)).exists
  refine ⟨m,?_⟩
  rw [← Nat.cast_smul_eq_nsmul (FieldAt v),Nat.cast_pow]
  exact hm

omit [Fintype I] [DecidableEq I] in
theorem divide_vector (v w : OddPlace F) (ne : v.p ≠ w.p) (n : ℕ)
    (x : standardGroup (I := I) w) : ∃ z, (v.p^n : ℕ) • z = x := by
  have outside : (v.p : 𝓞 F) ∉ w.val.asIdeal := fun h => ne (w.prime_match h)
  have unit : IsUnit (v.p : ringAt w) := by
    apply HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr
    have one := (w.val.valuation_eq_one_iff_notMem (K := F)).mpr outside
    rw [map_natCast,← HeightOneSpectrum.adicCompletion.valued_coe F w.val] at one
    change Valued.v (((ringAt w).subtype) (v.p : ringAt w)) = 1
    rw [map_natCast]
    rw [← map_natCast (algebraMap F (FieldAt w))]
    exact one
  let b := (unit.pow n).unit
  let z : standardGroup (I := I) w :=
    ⟨b.inv.val • x.val,fun i => (ringAt w).mul_mem b.inv.property (x.property i)⟩
  refine ⟨z,Subtype.ext ?_⟩
  change (v.p^n : ℕ) • (b.inv.val • x.val) = x.val
  have e : (v.p : FieldAt w)^n * b.inv.val = 1 := by
    have a := congrArg (ringAt w).subtype b.val_inv
    rw [map_mul,map_one] at a
    change (ringAt w).subtype ((v.p : ringAt w)^n) * b.inv.val = 1 at a
    rwa [map_pow,map_natCast] at a
  rw [← Nat.cast_smul_eq_nsmul (FieldAt w),Nat.cast_pow,smul_smul,e,one_smul]

end OddPlace

omit [DecidableEq I] [IsAlgClosed k] in
theorem DualMaps.at_different_prime (D : DualMaps F I k X Y H V) (q : TateQuotient B X)
    (f : H) (v w : OddPlace F) (ne : v.p ≠ w.p) (x : Vec I (FieldAt v)) (y : standardGroup w) :
    D.test w y (D.ev f (q.component v x)) = 0 := by
  obtain ⟨m,hm⟩ := v.clear_vector x
  obtain ⟨z,rfl⟩ := v.divide_vector w ne m y
  rw [map_nsmul,AddMonoidHom.nsmul_apply,← map_nsmul,← map_nsmul,← map_nsmul,
    (q.component_zero v _).mpr hm,map_zero,map_zero]

end
end ACSP.Arithmetic.HamiltonSplit
