import ACSP.CompletedRows
import ACSP.IntegralAxis

/-!
# Local isometry groups and their rational diagonal

At almost every place the compact open subgroup preserves the standard
lattice. A rational isometry and its inverse have only finitely many
denominators, so the rational diagonal lands in the restricted product.
-/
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

abbrev completedForm (B : QuaternionModel F D) (a : I → Fˣ) (v : Pl) :=
  (B.localModel (algebraMap F (v.adicCompletion F))).hermitian
    (localDiagonal a (algebraMap F (v.adicCompletion F)))

structure IsometryFactors (B : QuaternionModel F D) (a : I → Fˣ)
    (M : LocalGroups (HeightOneSpectrum (𝓞 F))) where
  model : ∀ v, M.G v ≃* (completedForm B a v).group
  topology : ∀ v, IsInducing (fun g => ((model v g).val : (I → B.completed v) → I → B.completed v))

namespace IsometryFactors
variable (T : IsometryFactors B a M)

def integral (v : Pl) (g : M.G v) : Prop :=
  ∀ i j, integralCoefficients B v ((T.model v g).val (Pi.basisFun (B.completed v) I i) j)

def standard : Prop :=
  ∀ᶠ v in cofinite, ∀ g, g ∈ M.K v ↔ T.integral v g ∧ T.integral v g⁻¹

def loc (v : Pl) : (B.hermitian a).group →* M.G v :=
  (T.model v).symm.toMonoidHom.comp (B.localGroup a (algebraMap F (v.adicCompletion F)))

theorem loc_apply (v : Pl) (g : (B.hermitian a).group) :
    T.model v (T.loc v g) = B.localGroup a (algebraMap F (v.adicCompletion F)) g :=
  (T.model v).apply_symm_apply _

theorem rational_integral (g : (B.hermitian a).group) :
    ∀ᶠ v in cofinite, T.integral v (T.loc v g) := by
  have h : ∀ᶠ v : Pl in cofinite, ∀ i j, integralCoefficients B v
      (B.toLocal (algebraMap F (v.adicCompletion F)) (g.val (Pi.basisFun D I i) j)) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => integral_rational _ _
  filter_upwards [h] with v hv
  intro i j
  rw [T.loc_apply,← basis_map (B.toLocal (algebraMap F (v.adicCompletion F))) i,
    localGroup,extendGroup_point]
  exact hv i j

theorem finite_denominators (std : T.standard) (g : (B.hermitian a).group) :
    ∀ᶠ v in cofinite, T.loc v g ∈ M.K v := by
  filter_upwards [std,T.rational_integral g,T.rational_integral g⁻¹] with v h a b
  exact (h _).mpr ⟨a,by rwa [← map_inv]⟩

def diagonal (std : T.standard) : (B.hermitian a).group →* M.H where
  toFun g := RestrictedProduct.mk (fun v => T.loc v g) (T.finite_denominators std g)
  map_one' := by
    apply RestrictedProduct.ext
    exact fun v => map_one (T.loc v)
  map_mul' g h := by
    apply RestrictedProduct.ext
    exact fun v => map_mul (T.loc v) g h

variable {u : Fin 3 → Fˣ} (Y : IsometryFactors B u M)

def plane (h : Y.standard) : AmbientPlane B u M := ⟨Y.loc,Y.finite_denominators h⟩

def actions (h : Y.standard) : (Y.plane h).LocalActions :=
  ⟨Y.model,Y.topology,Y.loc_apply⟩

theorem plane_standard (h : Y.standard) : (Y.actions h).standard := h

end IsometryFactors
end
end ACSP.Arithmetic
