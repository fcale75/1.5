import ACSP.MatrixMotion
import ACSP.SimilarForms

/-!
# Archimedean change of basis

A basis over the complex numbers suffices to define the ball
action at one infinite place. The basis need not be rational.
-/
namespace ACSP.Picard.NegativeLines
open Matrix
open scoped ComplexConjugate Matrix
noncomputable section
open Sim QuasiSplit Shear
variable {E : Type} [Field E] [StarRing E] [Algebra ℚ E]
    {H : Mat E} (φ : E →+* ℂ) (st : ∀ x, φ (star x) = conj (φ x))
local notation "J" => witt (1 : ℂ)

def embed : GU H →* GU (φ.mapMatrix H) where
  toFun g := ⟨(g.val.1,GeneralLinearGroup.map φ g.val.2),by
    have c : φ.mapMatrix ((starRingEnd E).mapMatrix g.val.2.val) =
        (starRingEnd ℂ).mapMatrix (φ.mapMatrix g.val.2.val) := Matrix.ext fun i j => st _
    have eq := congrArg φ.mapMatrix (show preservesUpTo H g.val from g.property)
    change φ.mapMatrix (_ * _ * _) = φ.mapMatrix (_ • _) at eq
    rw [map_mul,map_mul,c] at eq
    change (φ.mapMatrix g.val.2.val)ᵀ * φ.mapMatrix H *
      (starRingEnd ℂ).mapMatrix (φ.mapMatrix g.val.2.val) =
        (algebraMap ℚ ℂ g.val.1.val) • φ.mapMatrix H
    refine eq.trans ?_
    ext i j
    simp⟩
  map_one' := Subtype.ext (Prod.ext rfl (map_one _))
  map_mul' x y := Subtype.ext (Prod.ext rfl (map_mul _ _ _))

variable {R : GL (Fin 3) ℂ} (basis : pullForm R (witt (1:ℂ)) = φ.mapMatrix H)

def atInfinity : GU H →* GU J :=
  (guEquiv R (one_ne_zero : (1:ℂ) ≠ 0)
    (show pullForm R J = (1:ℂ) • φ.mapMatrix H from basis.trans (one_smul ℂ _).symm)).toMonoidHom.comp
    (embed φ st)

theorem undo (g : GU H) :
    φ.mapMatrix g.val.2.val =
      R.inv * (atInfinity φ st basis g).val.2.val * R.val := by
  change _ = R.inv * (R.val * φ.mapMatrix g.val.2.val * R.inv) * R.val
  rw [← mul_assoc,← mul_assoc,R.inv_val,one_mul,mul_assoc,R.inv_val,mul_one]

def domainAt : Domain (GU H) := by
  let Y := symmetricSpace (RingHom.id ℂ) (fun _ => rfl)
  let _ : MulAction (GU H) Y.D := MulAction.compHom _ (atInfinity φ st basis)
  let _ : ContinuousConstSMul (GU H) Y.D :=
    ⟨fun g => continuous_const_smul (atInfinity φ st basis g)⟩
  exact { D := Y.D }

end
end ACSP.Picard.NegativeLines
