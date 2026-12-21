import ACSP.LocalWeilTrace
import ACSP.TwoCharacterTrace

/-! # Comparing the two unordered characters on wild inertia

The Weil trace splits. Separately the trace on wild inertia is prescribed
by the two inducing characters. These assertions do not label the two
Weil characters or choose an ordering for each element of inertia.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

open TwoLines FiniteIdeles

namespace AtOdd

open LocalInertia
attribute [local instance] LocalInertia.closureNorm LocalInertia.ultra
local notation "K₂" => PadicAlgCl 2
local notation "Rec" => QuadraticForms.quadraticReciprocity F


def TraceComparison (v : Pl) (χ : (Fin 2 → (v.adicCompletion F)ˣ) →* K₂ˣ)
    (π : Galois F →* GL (Fin 2) K₂) : Prop :=
  (∃ α β : weilSubgroup v →* K₂ˣ, ∀ w : weilSubgroup v,
    (π ((Rec).decomposition v w.val)).val.trace = (α w).val + (β w).val) ∧
  ∃ (_ : Fact (below v).Prime) (e : v.adicCompletion F ≃+* ℚ_[below v]),
    Continuous e ∧ Continuous e.symm ∧ ∀ g ∈ wild ℚ_[below v],
    (π ((Rec).decomposition v (transport e g))).val.trace =
      (χ (GLTwo.coordinate 0 (wildUnit e g))).val + (χ (GLTwo.coordinate 1 (wildUnit e g))).val

theorem TraceComparison.ordered {χ : (Fin 2 → (v.adicCompletion F)ˣ) →* K₂ˣ}
    {π : Galois F →* GL (Fin 2) K₂} (h : TraceComparison v χ π) :
    WeilTrace v χ π := by
  obtain ⟨⟨α,β,tr⟩,hp,e,ce,cs,t⟩ := h
  let W := wild ℚ_[below v]
  let j : W →* weilSubgroup v := {
    toFun := fun g => ⟨transport e g.val,in_weil e ce g.property⟩
    map_one' := Subtype.ext (AlgEquiv.ext (fun x => (closureChart e).symm_apply_apply x))
    map_mul' := by
      intro x y
      apply Subtype.ext
      apply AlgEquiv.ext
      intro z
      change (closureChart e).symm (x.val (y.val ((closureChart e) z))) =
        (closureChart e).symm (x.val ((closureChart e) ((closureChart e).symm (y.val ((closureChart e) z)))))
      rw [RingEquiv.apply_symm_apply] }
  let u : W →* (Kᵥ)ˣ := {
    toFun := fun g => wildUnit e g.val
    map_one' := by simp [wildUnit]
    map_mul' := by intro x y; simp [wildUnit,mul_comm] }
  let X (i : Fin 2) := χ.comp ((GLTwo.coordinate i).comp u)
  have sum (g : W) : ((α.comp j) g).val + ((β.comp j) g).val =
      (X 0 g).val + (X 1 g).val := (tr (j g)).symm.trans (t g.val g.property)
  have ordered : ∃ a b : weilSubgroup v →* K₂ˣ,
      (∀ w : weilSubgroup v, (π ((Rec).decomposition v w.val)).val.trace =
        (a w).val + (b w).val) ∧ a.comp j = X 0 ∧ b.comp j = X 1 := by
    rcases two_character_trace _ _ _ _ sum with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨α,β,tr,a,b⟩
    exact ⟨β,α,fun w => (tr w).trans (add_comm _ _),b,a⟩
  obtain ⟨a,b,ta,ha,hb⟩ := ordered
  refine ⟨a,b,ta,?_⟩
  intro hp' e' ce' cs' g hg
  have same : e'.symm = e.symm := by
    have eq := (Padic.denseRange_ratCast (below v)).equalizer cs' cs (by
      funext q
      simp only [Function.comp_apply,map_ratCast])
    exact RingEquiv.ext (congrFun eq)
  have ee : e' = e := by simpa using congrArg RingEquiv.symm same
  subst e'
  exact ⟨DFunLike.congr_fun ha (⟨g,hg⟩ : W),DFunLike.congr_fun hb (⟨g,hg⟩ : W)⟩

end AtOdd
end FiniteIsometries
end
end ACSP.Arithmetic
