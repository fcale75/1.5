import ACSP.LocalFixed
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# From vanishing modulo invariants to the exact abelianization

The perfect group Γ maps densely into the arithmetic completion E.
Thus invariant locally constant characters can be tested on Γ, even if
the chosen action on the space X comes from E. For each prime, any field
of that characteristic suffices for testing vanishing.
-/
namespace ACSP.Kernel

variable {C E Γ : Type*} [Group C] [TopologicalSpace C]
    [Group E] [Group Γ] [MulDistribMulAction E C] [ContinuousConstSMul E C]

theorem prime_of_vanishing {k : Type*} [Field k] (ℓ : ℕ) [CharP k ℓ]
    (zero : ∀ x : X E C k, x = 0) : InvariantCharacters E C (ZMod ℓ) := by
  intro f add lc g x
  let ι : ZMod ℓ →+* k := ZMod.castHom (dvd_refl ℓ) k
  let y : V C k := ⟨fun c => ι (f c),fun a b => by simp [add],lc.comp ι⟩
  have inv : y ∈ invariants E C k :=
    (Submodule.Quotient.mk_eq_zero _).mp (zero ((invariants E C k).mkQ y))
  have h := congrArg (fun z : V C k => z.val x) (inv g⁻¹)
  apply ZMod.castHom_injective k
  simpa only [onV_apply,inv_inv] using h

section Completion
variable {C : Type*} [Group C] [TopologicalSpace C] [NonarchimedeanGroup C] [CompactSpace C]
    [TopologicalSpace E] [MulDistribMulAction E C] [ContinuousSMul E C] [Group.IsPerfect Γ]

/-- Last implication of Proposition 3.1. Neither an action on the closed
commutator quotient nor a prime-field reduction is required as input. -/
theorem iso_of_vanishing (j : Γ →* E) (dense : DenseRange j)
    (κ : C →* Multiplicative (ZMod 2)) (cont : Continuous κ)
    (surj : Function.Surjective κ) (met : Metaplectic E κ)
    (vanish : ∀ ℓ : ℕ, ℓ.Prime →
      ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ), ∀ x : X E C k, x = 0) :
    ∃ F : Ab C ≃ₜ+ ZMod 2, ∀ c : C, F (Additive.ofMul (q C c)) = (κ c).toAdd := by
  let : MulDistribMulAction Γ C := MulDistribMulAction.compHom C j
  have : ContinuousConstSMul Γ C :=
    ⟨fun g => show Continuous (fun x : C => j g • x) from continuous_const_smul (j g)⟩
  apply abelianization (Γ := Γ) κ cont surj
  · intro f add lc inv
    apply met f add lc
    intro g c
    have cl : IsClosed {a : E | f (a • c) = f c} :=
      (lc.comp_continuous (continuous_id.smul continuous_const)).isClosed_fiber _
    exact dense.induction_on g cl (fun a => inv a c)
  · intro ℓ hp f add lc g c
    obtain ⟨k,_,_,zero⟩ := vanish ℓ hp
    exact prime_of_vanishing ℓ zero f add lc (j g) c

end Completion

section Conjugation
variable {A : Type*} [Group A] (p : E →* A)

/-- The model of the above action for the actual kernel of a projection. -/
@[instance_reducible] def conjugation (N : Subgroup E) [N.Normal] :
    MulDistribMulAction E N :=
  MulDistribMulAction.compHom N (ConjAct.toConjAct.toMonoidHom : E →* ConjAct E)

attribute [local instance] conjugation

theorem conjugation_continuous [TopologicalSpace E] [IsTopologicalGroup E]
    (N : Subgroup E) [N.Normal] : ContinuousSMul E N := by
  constructor
  apply Continuous.subtype_mk
  exact (continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).mul continuous_fst.inv

theorem ker_inner : Inner p.ker p := by
  intro g hg
  exact ⟨⟨g,hg⟩,fun x => Subtype.ext rfl⟩

end Conjugation
end ACSP.Kernel
