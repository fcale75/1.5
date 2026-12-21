import ACSP.PolarizedAction

/-! # The rational action on the domain of polarized complex structures -/
namespace ACSP.Picard.NegativeLines
open Matrix
open scoped ComplexConjugate Matrix
noncomputable section
local notation "ι" => Complex.I

open Sim QuasiSplit Shear

variable {E : Type} [Field E] [StarRing E] [Algebra ℚ E]
    {H : Mat E} (φ : E →+* ℂ) (st : ∀ x, φ (star x) = conj (φ x))
    {R : GL (Fin 3) ℂ} (basis : pullForm R (witt (1:ℂ)) = φ.mapMatrix H)

def polarizedDomain : Domain (GU H) := by
  let Y := domainAt φ st basis
  let e : Y.D ≃ₜ Structures := polarizedBall
  let _ : PathConnectedSpace Structures := e.pathConnectedSpace
  let _ : LocallyCompactSpace Structures := e.symm.isClosedEmbedding.locallyCompactSpace
  let _ : MulAction (GU H) Structures := e.symm.toEquiv.mulAction (GU H)
  let _ : ContinuousConstSMul (GU H) Structures :=
    ⟨fun g => e.continuous.comp ((continuous_const_smul g).comp e.symm.continuous)⟩
  exact { D := Structures }

def toBall : (polarizedDomain φ st basis).D ≃ₜ (domainAt φ st basis).D :=
  polarizedBall.symm

theorem toBall_act (g : GU H) (J : (polarizedDomain φ st basis).D) :
    toBall φ st basis (g • J) = g • toBall φ st basis J :=
  polarizedBall.symm_apply_apply (g • toBall φ st basis J)

theorem action_formula (g : GU H) (J : (polarizedDomain φ st basis).D) (x : V) :
    (show Structures from g • J).val ((atInfinity φ st basis g).val.2.val *ᵥ x) =
      (atInfinity φ st basis g).val.2.val *ᵥ (show Structures from J).val x :=
  conjugateStructure_apply φ st basis g J x

end
end ACSP.Picard.NegativeLines
