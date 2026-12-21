import ACSP.PolynomialIsometry
import ACSP.TranslatedFrame
import ACSP.FrameProjection
import ACSP.FrameComponent
import ACSP.PlaneChart

/-!
# Isolating a rational translation in the moving frame

Use the original quaternionic basis for the arithmetic group, and
a hyperbolic pair over the quadratic field to write down translations.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open scoped NumberField.AdeleRing Quaternion
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Matrix QuasiSplit Depth Hermitian.Form
open scoped Matrix
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} (z : B.PlaneFrame d)
    {M : LocalGroups (HeightOneSpectrum (𝓞 F))} {p : ℕ} [Fact p.Prime]
local notation "E" => QuadraticAlgebra F B.a 0
local notation "H" => B.hermitian d
local notation "ι" => B.quad.toRingHom
local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

structure WittFrame (z : B.PlaneFrame d) where
  G : Matrix (Fin 3) (Fin 3) E
  gram : ∀ i j, (H).h (z.vectors i) (z.vectors j) = B.quad (G i j)
  A : GL (Fin 3) E
  c : E
  nc : c ≠ 0
  real : star c = c
  eq : A.valᵀ * G * (starRingEnd E).mapMatrix A.val = witt c

namespace WittFrame
variable {z} (W : WittFrame z) (b : Bool) (y u : QuadraticAlgebra F B.a 0) (hu : star u = -u)

omit [NumberField F] in
theorem fixed_scalar (B : QuaternionModel F D) (t : F) :
    star (algebraMap F (QuadraticAlgebra F B.a 0) t) =
    algebraMap F (QuadraticAlgebra F B.a 0) t := by
  apply B.quad_injective
  rw [B.quad_conj,B.quad.commutes,B.star_scalar]

local notation "Z" => z.basis (B.first_norm d) (by simp)

def motion (hu : star u = -u) (t : F) : (H).group :=
  ⟨columnAction ι Z (curve W.A b W.c y u t),by
    apply ((H).unitary_iff Z ι (starRingEnd E) W.G
      (fun x => (B.quad_conj x).symm) _ B.quad_injective _).mpr
    · exact curve_unitary W.A b W.c y u (fixed_scalar B) W.G W.eq W.real hu t
    · intro i j
      have h := W.gram i j
      rw [Picard.Sim.basis_vectors] at h
      exact h⟩

theorem motion_columns (t : F) (j : Fin 3) :
    (W.motion b y u hu t).val (z.vectors j) =
      combine ι z.vectors (curve W.A b W.c y u t).val j := by
  rw [Picard.Sim.basis_vectors z]
  exact columnAction_apply _ _ _ _

include hu in
theorem at_place (T : IsometryFactors B d M) (std : T.standard) (x : Place B ℚ_[p]) :
    (M.factor x.prime).incl (T.chart x (x.frameInclusion z
      (Matrix.SpecialLinearGroup.map x.firstEmbedding (changeSL W.A (translate b W.c y u))))) ∈
      adelic (T.diagonal std) (specialGroup z) := by
  rw [← curve_one (F := F),x.frame_projection z _ (W.motion_columns b y u hu 1),T.chart_rational]
  apply T.polynomial_single x.prime (W.motion b y u hu) _ std
  · apply Subtype.ext
    change columnAction ι Z (curve W.A b W.c y u (0 : F)) = 1
    rw [curve_zero,map_one]
  · intro t
    apply Subtype.ext
    change (columnAction ι Z (curve W.A b W.c y u t))⁻¹ = columnAction ι Z _
    rw [← map_inv,curve_inv]
  · intro t
    exact ⟨_,W.motion_columns b y u hu t⟩
  · exact PolynomialEntry.column ι (fun t => B.quad.commutes t) Z _
      (curve_poly W.A b W.c y u (fixed_scalar B))

end WittFrame
end
end ACSP.Arithmetic
