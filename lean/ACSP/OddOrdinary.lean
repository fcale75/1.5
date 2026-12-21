import ACSP.OrdinarySurfaceInput
import ACSP.OddFactorTransfer
import ACSP.AffineRestrictionKernel
import ACSP.PadicReduction

/-! # Theorem B at odd ramification with ordinary geometric cohomology

The inputs are centrality for two groups, the all-place metaplectic
kernel order, the surface theorems, and characteristic-zero local and
global comparisons for quaternionic forms. Reduction modulo two and
compatibility of the comparison with Hecke actions are conclusions
of earlier steps. -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]
    {B : QuaternionModel F D}

open Module

variable {W : Type} [AddCommGroup W] [Module D W] [FiniteDimensional D W]
    {H : Form D W} {σ : F →+* ℝ} {e : W} {a : F} {m : ℕ}
    [CharZero D]
    (sig : Signature H σ e a) (dim : 3 + m = finrank D W)

local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable (hd : B.definite)
local notation "norms" => QuadraticForms.reduced_norm F
local notation "Z₁" => FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
  (FiniteQuaternions.ordinary B)

open FiniteIsometries

open IntegralRows
open scoped Classical

open LocalGroups
variable [IsTotallyReal F]

set_option maxHeartbeats 4700000 in
include dim in
theorem odd_ordinary
    (r : RamifiedPrime B)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (mp : Affine.restrictionOrder (sig.diagonal m) B.a B.b)
    (surface : Picard.OrdinarySurface B.a σ (Units.mk0 a sig.nonzero))
    (recD : DivisionCorrespondence r.v r.completion.Carrier)
    {family : Set (HeckeDataAt r.v)} {ι : PadicAlgCl 2 ≃+* ℂ}
    (transfer : factorTransfer (r := r.divisionPlace) (Z₁) recD family)
    (preserve : preservesDivisionDepth (r := r.divisionPlace) (alg := r.completion.algebra)
      r.completion.model recD)
    (good : goodAttachment family ι) (localMatch : wildCompatibility family ι) :
    Principal.ModelOrderTwo ((standardModel B (Fin 3 ⊕ Fin m) (sig.diagonal m)).transport
      (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm) := by
  obtain ⟨π,_⟩ := Hecke.padic_reduction 2
  have residual := r.residual_of_factors (PositiveNorms.model norms hd σ) hd recD
    (π := π) transfer preserve good localMatch
  have orderTwo : Affine.metaplectic (sig.diagonal m) B.a B.b :=
    (Affine.metaplectic_iff_order (I := Fin 3 ⊕ Fin m) (sig.diagonal m) B.a B.b).mpr mp
  have surf : Picard.HeckeIdealSurface B.a σ (Units.mk0 a sig.nonzero) :=
    Picard.OrdinarySurface.hecke (a := B.a) (σ := σ) (c := Units.mk0 a sig.nonzero) surface
  exact @ACSP.Arithmetic.odd_hecke_ideals F D _ _ _ _ _ B W _ _ _ H σ e a m _ sig dim hd _
    r ambient plane surf (AlgebraicClosure (ZMod 2)) _ _ ι π residual orderTwo

end
end ACSP.Arithmetic
