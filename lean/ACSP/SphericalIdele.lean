import ACSP.SphericalScalar
import ACSP.QuaternionOrder

/-! # The central idèle of the good Hecke operator -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain FiniteIdeles
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L M : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {Y : AmbientPlane B d M}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

namespace LocalAlgebras
open Matrix LocalGroups ClassSet Neighbor
variable (J : LocalAlgebras B P)


theorem standard_scalar {v : HeightOneSpectrum (𝓞 F)} (S : Standard L v (P.norms.n v)) (u : (v.adicCompletion F)ˣ) :
    S.chart (GeneralLinearGroup.scalar (Fin 2) u) = J.scalar v u := by
  apply (J.model v).injective
  rw [J.scalar_apply]
  apply Units.ext
  let e := S.chart.toMulEquiv.trans (J.model v).toMulEquiv
  refine chart_scalar e ?_ ?_ u
  · intro g
    have eq := (J.norm v (S.chart g)).symm
    rw [S.det,GeneralLinearGroup.val_det_apply] at eq
    exact eq
  intro x
  exact ⟨_,QuaternionAlgebra.self_add_star' x⟩

theorem hecke_scalar {U : OpenSubgroup L.H} {p r : Pl}
    (cp : IsCompact (U : Set L.H)) (q : P.norms.primes U p r) :
    J.points.scalar (P.norms.ν (Norms.operator cp q).element) =
    Norms.embedGL (N := P.norms) q.property.split.some
      (GeneralLinearGroup.scalar (Fin 2) (Standard.exists_uniformizer q.val (F := F)).choose) := by
  let a := (Norms.operator cp q).element
  let u := (Standard.exists_uniformizer q.val (F := F)).choose
  let M := q.property.split.some
  change J.points.scalar (P.norms.ν a) =
    (L.factor q.val).incl (M.chart (GeneralLinearGroup.scalar (Fin 2) u))
  rw [standard_scalar J M u]
  apply RestrictedProduct.ext
  intro w
  change J.scalar w (component w (P.norms.ν a)) =
    (L.factor w).proj ((L.factor q.val).incl (J.scalar q.val u))
  rw [Norms.at_place]
  change J.scalar w (P.norms.n w ((L.factor w).proj
    ((L.factor q.val).incl (M.chart (SplitCoordinates.dilation u))))) = _
  by_cases eq : w = q.val
  · subst w
    rw [(L.factor q.val).left,(L.factor q.val).left,M.dilation_det]
  rw [L.disjoint eq,L.disjoint eq,map_one,map_one]

end LocalAlgebras
end
end ACSP.Arithmetic
