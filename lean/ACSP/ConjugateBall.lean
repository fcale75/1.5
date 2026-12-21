import ACSP.PolarizedDomain

/-! # Conjugating the infinite embedding and the Witt basis together -/
namespace ACSP.Picard.NegativeLines
open Matrix
open scoped ComplexConjugate Matrix
noncomputable section
open Sim QuasiSplit Shear
local notation "c" => (starRingEnd ℂ)
local notation "W" => witt (1 : ℂ)

def barLine (x : Line) : Line :=
  ⟨conj ∘ x.val,by
    refine ⟨by simp [x.property.1],?_⟩
    have h : pair (conj ∘ x.val) (conj ∘ x.val) = conj (pair x.val x.val) := by
      simp [pair]
    rw [form,h,Complex.conj_re]
    exact x.property.2⟩

theorem barLine_involutive : Function.Involutive barLine := by
  intro x
  exact Subtype.ext (funext fun i => starRingEnd_self_apply (x.val i))

theorem continuous_barLine : Continuous barLine := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact Complex.continuous_conj.comp ((continuous_apply i).comp continuous_subtype_val)

def barBall : Line ≃ₜ Line where
  toFun := barLine
  invFun := barLine
  left_inv := barLine_involutive
  right_inv := barLine_involutive
  continuous_toFun := continuous_barLine
  continuous_invFun := continuous_barLine

theorem bar_normalize {u v : V} (hu : form u < 0) (hv : form v < 0)
    (e : v = conj ∘ u) : barLine (normalize u hu) = normalize v hv := by
  subst v
  apply Subtype.ext
  funext i
  simp [barLine,normalize]

variable {E : Type} [Field E] [StarRing E] [Algebra ℚ E]
    {H : Mat E} {φ : E →+* ℂ} {R : GL (Fin 3) ℂ}
    (basis : pullForm R W = φ.mapMatrix H)

omit [StarRing E] [Algebra ℚ E] in
theorem bar_basis (b : pullForm R W = φ.mapMatrix H) :
    pullForm (GeneralLinearGroup.map c R) W = ((c).comp φ).mapMatrix H := by
  have e := congrArg ((c).mapMatrix : Mat ℂ →+* Mat ℂ) b
  rw [pullForm,map_mul,map_mul,map_witt] at e
  exact e

variable (st : ∀ x, φ (star x) = conj (φ x))
    (st' : ∀ x, ((c).comp φ) (star x) = conj (((c).comp φ) x))

theorem bar_matrix (g : GU H) :
    (atInfinity ((c).comp φ) st' (bar_basis basis) g).val.2.val =
    (c).mapMatrix (atInfinity φ st basis g).val.2.val := by
  change (GeneralLinearGroup.map c R).val * ((c).comp φ).mapMatrix g.val.2.val *
    (GeneralLinearGroup.map c R).inv = (c).mapMatrix (R.val * φ.mapMatrix g.val.2.val * R.inv)
  rw [map_mul,map_mul]
  rfl

theorem bar_act (g h : GU W) (e : h.val.2.val = (c).mapMatrix g.val.2.val) (x : Line) :
    barLine (act (RingHom.id ℂ) (fun _ => rfl) g x) =
      act (RingHom.id ℂ) (fun _ => rfl) h (barLine x) := by
  apply bar_normalize
  change h.val.2.val *ᵥ (conj ∘ x.val) = conj ∘ (g.val.2.val *ᵥ x.val)
  rw [e]
  exact funext fun i => (RingHom.map_mulVec (c) _ _ i).symm

def conjugateDomain : (domainAt φ st basis).D ≃ₜ
    (domainAt ((c).comp φ) st' (bar_basis basis)).D := barBall

theorem conjugateDomain_act (g : GU H) (x : (domainAt φ st basis).D) :
    conjugateDomain basis st st' (g • x) = g • conjugateDomain basis st st' x :=
  bar_act _ _ (bar_matrix basis st st' g) x

end
end ACSP.Picard.NegativeLines
