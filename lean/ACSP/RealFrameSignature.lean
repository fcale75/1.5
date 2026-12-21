import ACSP.RealFrameGroup
import ACSP.FrameSignature

/-! # Applying simple connectedness at every real embedding of the ground field -/
namespace ACSP.Arithmetic.RealIsometries
noncomputable section
open Hermitian Hermitian.QuaternionModel
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
variable {F D V : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    [AddCommGroup V] [Module D V] {B : QuaternionModel F D} {H : Form D V}
    {σ : F →+* ℝ} {e : V} {a : F}

include B in
theorem signature_simply (sig : Signature H σ e a) (hd : B.definite)
    (m : ℕ) (τ : F →+* ℝ) : SimplyConnectedSpace (points B (sig.diagonal m) τ) := by
  let j := (Sum.inl 0 : Fin 3 ⊕ Fin m)
  let d := localDiagonal (sig.diagonal m) τ
  have other (k) (h : k ≠ j) : 0 < (d k).val := by
    change 0 < τ ((oneNegative (Units.mk0 a sig.nonzero) m k).val)
    rw [positive_entries _ _ _ h,Units.val_one,map_one]
    exact zero_lt_one
  have entry : (d j).val = τ a := by
    change τ ((oneNegative (Units.mk0 a sig.nonzero) m j).val) = _
    simp [oneNegative,j]
  by_cases h : τ = σ
  · apply one_negative_group (B.localModel τ) d (hd τ).1 (hd τ).2 j _ other
    rw [entry,h]
    exact sig.2.1
  apply definite_group (B.localModel τ) d (hd τ).1 (hd τ).2
  intro k
  by_cases eq : k = j
  · rw [eq,entry]
    exact sig.other τ h
  exact other k eq

end
end ACSP.Arithmetic.RealIsometries
