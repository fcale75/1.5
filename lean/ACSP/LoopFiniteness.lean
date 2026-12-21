import ACSP.CoverPullback
import ACSP.DetectOnIntegral

/-! # Finiteness from one fundamental group per component -/
namespace ACSP.Picard.Singular
open scoped unitInterval
noncomputable section
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]
    {x y z : X}
local notation "Q" => Path.Homotopic.Quotient
open Path.Homotopic.Quotient

def finiteComponentsFG (X : Type) [TopologicalSpace X] : Prop :=
  ∃ s : Set X, s.Finite ∧ (∀ x, ∃ y ∈ s, Joined y x) ∧
    ∀ y ∈ s, Group.FG (FundamentalGroup X y)

theorem finite_loopCharacters (k : Type) [Field k] [Finite k] (h : finiteComponentsFG X) :
    Finite (loopCharacters X k) := by
  obtain ⟨s,fin,meet,fg⟩ := h
  have := fin.to_subtype
  have family (y : s) : Finite (FundamentalGroup X y.val →* Multiplicative k) := by
    have : Group.FG (FundamentalGroup X y.val) := fg _ y.property
    exact Arithmetic.finite_homs_of_fg
  apply Finite.of_injective (fun χ : loopCharacters X k => fun y : s => loopHom χ y.val)
  intro φ ψ e
  apply Subtype.ext
  funext x p
  obtain ⟨y,hy,⟨q⟩⟩ := meet x
  let r := mk q
  let v : FundamentalGroup X y := r.trans (p.trans r.symm)
  have eq : φ.val y v = ψ.val y v :=
    congrArg Multiplicative.toAdd (DFunLike.congr_fun (congrFun e ⟨y,hy⟩) v)
  exact (φ.property.2 y x r p).symm.trans (eq.trans (ψ.property.2 y x r p))

theorem CoverGroups.finite_characters (P : CoverGroups X) (k : Type) [Field k] [Finite k]
    (h : finiteComponentsFG X) : Finite (P.characters k) := by
  have := finite_loopCharacters k h
  exact Finite.of_injective (P.restrictLoops k) (fun _ _ => P.unique_extension)

end
end ACSP.Picard.Singular
