import ACSP.IsometryFactors

/-! # The split coordinates in the actual local isometry group -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Sp Topology NumberField IsDedekindDomain Filter Module
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation

variable {F D I J : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {a : I → Fˣ} {d : I ⊕ J → Fˣ}
    {M N : LocalGroups (HeightOneSpectrum (𝓞 F))} {t : ℕ} [Fact t.Prime]
local notation "Pl" => HeightOneSpectrum (𝓞 F)

namespace IsometryFactors
variable (Q : IsometryFactors B a M) (x : Place B ℚ_[t])

def symplectic : GroupSp I ℚ_[t] ≃* M.G x.prime :=
  (x.completedRows a).equiv.trans (Q.model x.prime).symm

theorem symplectic_apply (g : GroupSp I ℚ_[t]) :
    Q.model x.prime (Q.symplectic x g) = (x.completedRows a).equiv g :=
  (Q.model x.prime).apply_symm_apply _

theorem symplectic_ct : Continuous (Q.symplectic x) := by
  apply (Q.topology x.prime).continuous_iff.mpr
  simp only [Function.comp_def,Q.symplectic_apply]
  exact (x.rows_embedding a).continuous

theorem symplectic_symm_ct : Continuous (Q.symplectic x).symm := by
  apply (x.rows_embedding a).isInducing.continuous_iff.mpr
  have h (u : M.G x.prime) :
      (x.completedRows a).equiv ((Q.symplectic x).symm u) = Q.model x.prime u :=
    (Q.symplectic_apply x _).symm.trans
      (congrArg (Q.model x.prime) ((Q.symplectic x).apply_symm_apply u))
  simp only [Function.comp_def,h]
  exact (Q.topology x.prime).continuous

def chart : GroupSp I ℚ_[t] ≃ₜ* M.G x.prime :=
  { Q.symplectic x with
    continuous_toFun := Q.symplectic_ct x
    continuous_invFun := Q.symplectic_symm_ct x }

theorem chart_rational (g : (B.hermitian a).group) :
    Q.chart x (x.splitMap a g) = Q.loc x.prime g := by
  apply (Q.model x.prime).injective
  change Q.model x.prime (Q.symplectic x _) = _
  rw [Q.symplectic_apply,Q.loc_apply]
  exact x.rows_scalar a g

end IsometryFactors

namespace AmbientPlane.LocalActions
variable {u : Fin 3 → Fˣ} {Y : AmbientPlane B u M} (Q : Y.LocalActions) (x : Place B ℚ_[t])

def asFactors : IsometryFactors B u M := ⟨Q.model,Q.topology⟩

abbrev symplectic := Q.asFactors.symplectic x

theorem symplectic_apply (g : GroupSp (Fin 3) ℚ_[t]) :
    Q.model x.prime (Q.symplectic x g) = (x.completedRows u).equiv g :=
  Q.asFactors.symplectic_apply x g

theorem symplectic_ct : Continuous (Q.symplectic x) := Q.asFactors.symplectic_ct x

theorem symplectic_symm_ct : Continuous (Q.symplectic x).symm := Q.asFactors.symplectic_symm_ct x

def chart : Y.Chart x where
  e := Q.asFactors.chart x
  scalar g := by
    apply (Q.model x.prime).injective
    change Q.model x.prime (Q.symplectic x _) = _
    rw [Q.symplectic_apply,Q.diagonal]
    exact x.rows_scalar u g

end AmbientPlane.LocalActions
end
end ACSP.Arithmetic
