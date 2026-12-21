import ACSP.HamiltonTraceLevel

/-! # The unit in the local alternating form after a change of integral basis -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian NumberField IsDedekindDomain Sp Sp.Parameter
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
noncomputable section
variable {F : Type} [Field F] [NumberField F] (v : OddPlace F)
local notation "Kᵥ" => FieldAt v
local notation "Oᵥ" => ringAt v


namespace OddPlace
variable (k : Type) [Field k] [CharP k 2] [IsAlgClosed k]
attribute [local instance] prime_fact padicAlgebra scalar_continuous finite

def adjusted (c : ℕ) (u : (ringAt v)ˣ) : Multiplicative (FieldAt v) →* kˣ :=
  scaled (v.character k c) u.val.val

theorem adjusted_apply (c : ℕ) (u : (ringAt v)ˣ) (x : Kᵥ) :
    v.adjusted k c u (.ofAdd x) = rationalCharacter v.p (v.nonzero k)
      (v.localTrace (2^c * (idele F v.val).val * (u.val.val*x))) := rfl

theorem adjusted_dual (c : ℕ) (u : (ringAt v)ˣ) :
    SelfDual (ringAt v) (v.adjusted k c u) := by
  have h := v.character_dual k c
  constructor
  · exact fun x hx => h.integral _ ((ringAt v).mul_mem u.val.property hx)
  intro x test
  have good : u.val.val * x ∈ ringAt v := by
    apply h.detect
    intro y hy
    rw [mul_assoc]
    exact test y hy
  have e : u.inv.val * u.val.val = 1 := congrArg Subtype.val u.inv_val
  have mem := (ringAt v).mul_mem u.inv.property good
  rwa [← mul_assoc,e,one_mul] at mem

end OddPlace

theorem integral_form {I : Type} [Fintype I] [DecidableEq I]
    (x y : Vec I (FieldAt v)) (hx : x ∈ Sp.Parameter.lattice (ringAt v)) (hy : y ∈ Sp.Parameter.lattice (ringAt v)) :
    Sp.form x y ∈ ringAt v := by
  obtain ⟨p,q,rfl⟩ := Sp.split x
  obtain ⟨r,s,rfl⟩ := Sp.split y
  rw [form_pair]
  apply (ringAt v).add_mem
  · exact (ringAt v).neg_mem ((ringAt v).sum_mem fun b _ =>
      (ringAt v).mul_mem (hx (.inl b)) (hy (.inr b)))
  exact (ringAt v).sum_mem fun b _ => (ringAt v).mul_mem (hx (.inr b)) (hy (.inl b))


end
end ACSP.Arithmetic.HamiltonSplit

