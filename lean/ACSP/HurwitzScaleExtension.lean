import ACSP.HurwitzScaleIntegral

/-! # Compatibility of scalar conjugation with extension of coefficients -/
namespace ACSP.Hermitian.QuaternionModel
open Module
noncomputable section
variable {I F D P : Type} [Fintype I] [DecidableEq I] [Field F] [Ring D] [StarRing D]
    [Algebra F D] [Field P] (B : QuaternionModel F D) (d : I → Fˣ)
    (b : Dˣ) {s : Fˣ} (norm : b.val * star b.val = algebraMap F D s.val)
    (σ : F →+* P)
local notation "ι" => B.toLocal σ
local notation "β" => Units.map (RingHom.toMonoidHom (B.toLocal σ)) b
local notation "C" => B.localModel σ
local notation "a" => localDiagonal d σ

omit [Fintype I] [DecidableEq I] in
include norm in
theorem scalar_norm_local :
    (β).val * star (β).val = algebraMap P (B.Local σ) (Units.map σ.toMonoidHom s).val := by
  change (ι) b.val * star ((ι) b.val) = algebraMap P (B.Local σ) (σ s.val)
  rw [← B.local_star,← map_mul,norm,local_scalar]

theorem scalar_point (g : (B.hermitian d).group) (x : I → D) :
    ((C).scalarAction (a) (β) (B.scalar_norm_local b norm σ) (B.localGroup d σ g)).val
      ((ι) ∘ x) = (ι) ∘ (B.scalarAction d b norm g).val x := by
  have e : (fun j => (ι) (x j) * (ι) b.inv) = (ι) ∘ (fun j => x j * b.inv) := by
    funext j
    simp only [Function.comp_apply,map_mul]
  change (fun i => (B.localGroup d σ g).val (fun j => (ι) (x j) * (ι) b.inv) i * (ι) b.val) =
    (ι) ∘ (fun i => g.val (fun j => x j * b.inv) i * b.val)
  rw [e,localGroup,extendGroup_point]
  funext i
  simp only [Function.comp_apply,map_mul]

theorem scalar_extension (g : (B.hermitian d).group) :
    B.localGroup d σ (B.scalarAction d b norm g) =
      (C).scalarAction (a) (β) (B.scalar_norm_local b norm σ) (B.localGroup d σ g) := by
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply (Pi.basisFun (B.Local σ) I).ext
  intro i
  rw [← basis_map (ι) i]
  exact (extendGroup_point (ι) (B.local_form d σ) _ _).trans
    (B.scalar_point d b norm σ g _).symm

end
end ACSP.Hermitian.QuaternionModel
