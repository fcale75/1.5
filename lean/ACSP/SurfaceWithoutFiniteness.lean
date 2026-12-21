import ACSP.UnrestrictedScalarVanishing
import ACSP.SurfaceToralComparison

/-! # From localized cohomology over the prime field to the surface argument

The proof avoids class numbers and finite generation of unitary groups.
It uses descent for principal levels over the algebraic closure and
a common denominator for the finite coefficient cocycles at each level.
-/
namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Shear Ball
open scoped Matrix NumberField.AdeleRing
noncomputable section
variable {F I k : Type} [Field F] [NumberField F] {a : F}
    [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
attribute [local instance] hausdorff disconnected_space
variable (t : ℕ) [Fact t.Prime] (H : Mat (QuadraticAlgebra F a 0))
local notation "G" => awayGroup t H
local notation "M" => full t H
local notation "δ" => diagonalAway t H
variable [Fintype I] [Field k]


variable (K : Type) [Field K] [Algebra K k]


open DoubleCosets
open scoped TensorProduct

set_option maxHeartbeats 2300000 in
theorem localizedAtSmallLevels.compared [Finite K] [Algebra.IsAlgebraic K k]
    [Nonempty I] {A : GL (Fin 3) E} {τ : I → E →+* ℚ_[t]} {P : SpectralData t I k}
    (Y : Domain (GU A.val)) (ctr : ContractibleSpace Y.D)
    (bounds : MatrixBounds A.val Y.D) (cov : Covers τ) (tk : (t:k) ≠ 0)
    (van : localizedAtSmallLevels t A.val K P τ Y) :
    comparedAtSmallLevels t A.val P τ Y := by
  obtain ⟨W,h⟩ := van
  refine ⟨W,fun U le cp => ?_⟩
  let _ : MulAction (GU A.val) ((awayGroup t A.val) ⧸ U.toSubgroup) :=
    Cosets.left (diagonalAway t A.val) U.toSubgroup
  let r := (atSplit τ (fun _ => 1)).comp (GU A.val).subtype
  let X := (awayGroup t A.val) ⧸ U.toSubgroup
  let T := DoubleCosets.cohomology (diagonalAway t A.val) r U.toSubgroup Y.D K
  have fin := (T.extend k).restrict_vanishing P (h U le cp)
  let f := DoubleCosets.comparison (diagonalAway t A.val) r U.toSubgroup
    (fun _ _ => rfl) Y.D K
  have small : P.vanishes ((Copies.cohomology r X Y.D K).extend k) :=
    FiniteComparison.vanishing P (f.scalar k) fin
  have desc := principal_descent t (A := A) Y ctr bounds cov tk U cp
  let S := Copies.cohomology r X Y.D k
  exact ⟨fun q => Singular.H1 (Base r X Y.D q) k,inferInstance,inferInstance,S,
    ⟨⟨fun _ _ => LinearMap.id,fun _ _ => Function.injective_id,fun _ _ _ _ => rfl⟩⟩,
    Copies.vanish_after_extension P K desc small⟩

end
end ACSP.Picard.Sim.Away.Quadratic

namespace ACSP.Picard
open NumberField Auxiliary Matrix Hermitian.QuaternionModel QuasiSplit NegativeLines
open scoped Matrix
noncomputable section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (σ : F →+* ℝ)
local notation "E" => QuadraticAlgebra F a 0
local notation "ι" => algebraMap F (QuadraticAlgebra F a 0)
local instance : NumberField E := NumberField.of_module_finite F E

open Sim.PEL


open Sim Shear
variable {a σ} {c : Fˣ}

set_option maxHeartbeats 3200000 in
theorem LocalizedShimura.fixed (h : LocalizedShimura a σ c) : FixedShimura a σ c := by
  let d : Fin 3 → Fˣ := ![c,1,1]
  intro ha cm neg pos other pol pel reduced simple L hd _ Y hY ℓ hl
  obtain ⟨b,hb⟩ := h ha cm neg pos other pol pel reduced simple L hd
    (positive_dimension ha d L σ neg pos other) Y hY ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st τ ex cov _ _ _
  obtain ⟨P,van⟩ := hb t gt large ne st τ ex cov (Geometric.integral_tower d st τ ex)
  refine ⟨P.spectral (distinct_coefficients ne),?_⟩
  have hy := (realizes_class_iff ha d σ neg pos other L Y).mp hY
  have hf := st.subfield (IsScalarTower.toAlgHom ℚ F E)
  have : Nonempty (F →ₐ[ℚ] ℚ_[t]) := Fintype.card_pos_iff.mp
    (by rw [hf.count]; exact Module.finrank_pos)
  obtain ⟨φ,u,hp⟩ := positive_extension ha σ
  obtain ⟨R,hr⟩ := complex_basis (fun i => σ (d i).val) neg pos
  have eq : Sim.pullForm R (witt (1:ℂ)) = φ.mapMatrix (diagonalForm a d) :=
    hr.trans (form_at u d).symm
  obtain ⟨f,hf⟩ := Realizes.equivariant d hy (realizes_polarized ha d σ other φ u hp eq)
  let e := f.trans (toBall φ (conjugate_quadratic ha φ) eq)
  have act (g : GU (diagonalForm a d)) (x : Y.D) : e (g • x) = g • e x := by
    rw [show e (g • x) = toBall φ (conjugate_quadratic ha φ) eq (f (g • x)) from rfl,
      hf,toBall_act]
    rfl
  have ctr : ContractibleSpace Y.D := e.contractibleSpace_iff.mpr Ball.negative_contractible
  have bounds := transfer_bounds (Y := Y) (Y' := domainAt φ (conjugate_quadratic ha φ) eq)
    e act (all_bounds ha u eq other)
  exact Sim.Away.Quadratic.localizedAtSmallLevels.compared t (ZMod ℓ)
    (A := GeneralLinearGroup.map (algebraMap F E) (gramMatrix d)) Y ctr bounds cov
    (CharP.cast_ne_zero_of_ne_of_prime (AlgebraicClosure (ZMod ℓ)) (Fact.out : t.Prime) ne) van

theorem SurfaceComparison.fixed (h : SurfaceComparison a σ c) : FixedShimura a σ c :=
  h.localized.fixed

end
end ACSP.Picard
