import ACSP.DescentIsomorphism
import ACSP.DescentArithmetic
import ACSP.PrimeShimura

/-! # Finiteness for the singular tower from one arithmetic level -/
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
def descentAtSmallLevels (P : SpectralData t I k) (τ : I → E →+* ℚ_[t]) (Y : Domain (GU H)) : Prop :=
  ArithmeticFiniteness ((diagonalAway t H).prod
    ((atSplit τ (fun _ => 1)).comp (GU H).subtype)) ∧
  ∃ W : OpenSubgroup (G), ∀ U : OpenSubgroup (G), U ≤ W → IsCompact (U : Set (G)) →
    ((DoubleCosets.cohomology (diagonalAway t H)
      ((atSplit τ (fun _ => 1)).comp (GU H).subtype) U.toSubgroup Y.D K).extend k).vanishes P

set_option maxHeartbeats 2200000 in
theorem descentAtSmallLevels.prime [Finite K] [Nonempty I] {A : GL (Fin 3) E}
    {τ : I → E →+* ℚ_[t]} {P : SpectralData t I k}
    (Y : Domain (GU A.val)) (ctr : ContractibleSpace Y.D)
    (bounds : MatrixBounds A.val Y.D) (cov : Covers τ)
    (van : descentAtSmallLevels t A.val K P τ Y) :
    primeAtSmallLevels t A.val K P τ Y := by
  obtain ⟨arith,W,h⟩ := van
  refine ⟨W,fun U le cp => ?_⟩
  let _ : MulAction (GU A.val) ((awayGroup t A.val) ⧸ U.toSubgroup) :=
    Cosets.left (diagonalAway t A.val) U.toSubgroup
  let r := (atSplit τ (fun _ => 1)).comp (GU A.val).subtype
  let X := (awayGroup t A.val) ⧸ U.toSubgroup
  have : IsTopologicalGroup (awayGroup t A.val) :=
    (awayEquiv t A.val).toHomeomorph.isInducing.isTopologicalGroup (awayEquiv t A.val)
  have hp : ProperlyDiscontinuousSMul (GU A.val) (Copies r X Y.D 0) :=
    (integral_level t A.val).proper_of_bounds (H := A) cov bounds cp
      (pullLevel t A.val (full t A.val).base).isOpen
  let _ : ∀ q, ProperlyDiscontinuousSMul (GU A.val) (Copies r X Y.D q) :=
    fun q => Copies.proper q
  have free : Cosets.Free (diagonalAway t A.val) (atSplit τ (fun _ => 1)) U.toSubgroup :=
    Cosets.free_split _ _ _ _ (Classical.arbitrary I)
  let _ : ∀ q, IsCancelSMul (GU A.val) (Copies r X Y.D q) :=
    fun q => free.cancel q (by infer_instance)
  let T := DoubleCosets.cohomology (diagonalAway t A.val) r U.toSubgroup Y.D K
  refine ⟨fun V => Singular.H1 (DoubleCosets.Space (diagonalAway t A.val) r U.toSubgroup Y.D V) K,
    inferInstance,inferInstance,T,?_,⟨⟨fun _ _ => LinearMap.id,
    fun _ _ => Function.injective_id,fun _ _ _ _ => rfl⟩⟩,h U le cp⟩
  intro q neat
  have := arith.finite (U := U.toSubgroup) U.isOpen cp (LocalLevel.principal t I q) K
  exact Finite.of_injective _ (descentComparison_bijective (D := Y.D) (k := K)
    (diagonalAway t A.val) r U.toSubgroup (fun _ _ => rfl) q neat).1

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


def DescentShimura (c : Fˣ) : Prop :=
  let d : Fin 3 → Fˣ := ![c,1,1]
  (∀ ν : F →+* ℝ, ν a < 0) → IsCMField E →
    σ (d 0).val < 0 → (∀ i, i ≠ 0 → 0 < σ (d i).val) →
    (∀ ν : F →+* ℝ, ν ≠ σ → ∀ i, 0 < ν (d i).val) →
    Polarized (diagonalForm a d) →
    Sim.Geometric.PELFunctor a d →
    Sim.Geometric.ReducedSimple a d →
    Sim.Geometric.SimpleOver a d (AlgebraicClosure ℚ) →
    ∀ L : RealStructures a d, HodgeConditions d L →
    Module.finrank ℂ (positiveTangent d L) = 2 →
    ∀ Y : Sim.Domain (Sim.GU (diagonalForm a d)), RealizesClass d L Y →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ b : ℕ,
    ∀ (t : ℕ) [Fact t.Prime], b < t → 3 < t → ∀ ne : ℓ ≠ t, ∀ st : SplitAt E t,
    ∀ (τ : (F →ₐ[ℚ] ℚ_[t]) → E →+* ℚ_[t]),
    (∀ i (x : F), τ i (algebraMap F E x) = i x) →
    Sim.Covers τ → Sim.Geometric.IntegralTower d st τ →
    ∃ P : Sim.LocalComparison t (F →ₐ[ℚ] ℚ_[t]) (AlgebraicClosure (ZMod ℓ)),
      Sim.Away.Quadratic.descentAtSmallLevels t (diagonalForm a d) (ZMod ℓ)
        (P.spectral (distinct_coefficients ne)) τ Y

open Sim Shear

variable {a σ} {c : Fˣ}

set_option maxHeartbeats 2900000 in
theorem DescentShimura.prime (h : DescentShimura a σ c) : PrimeShimura a σ c := by
  let d : Fin 3 → Fˣ := ![c,1,1]
  intro ha cm neg pos other pol pel reduced simple L hd dim Y hY ℓ hl
  obtain ⟨b,hb⟩ := h ha cm neg pos other pol pel reduced simple L hd dim Y hY ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st τ ex cov integral
  obtain ⟨P,van⟩ := hb t gt large ne st τ ex cov integral
  refine ⟨P,?_⟩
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
  exact Sim.Away.Quadratic.descentAtSmallLevels.prime t (ZMod ℓ)
    (A := GeneralLinearGroup.map (algebraMap F E) (gramMatrix d)) Y ctr bounds cov van

end
end ACSP.Picard
