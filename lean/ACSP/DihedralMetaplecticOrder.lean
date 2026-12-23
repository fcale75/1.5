import ACSP.TheoremBArithmetic
import ACSP.DihedralBinarySign
import ACSP.MetaplecticCoordinates

/-! # The order-two input in the original coordinates -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Kernel Topology NumberField IsDedekindDomain
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
noncomputable section

theorem TrivialAway.in_coordinates {R T ι : Type} [Group R] [Group T]
    {N : LocalGroups ι} {ρ : R →* N.H} {v : ι} (h : TrivialAway ρ v) (e : T ≃* R) :
    TrivialAway (ρ.comp e.toMonoidHom) v := by
  have := (N.factor v).normal
  let q := QuotientGroup.mk' (N.factor v).incl.range
  have : Subsingleton (MeasurableMeta (q.comp ρ)) := h
  have eq : Nat.card (MeasurableMeta ((q.comp ρ).comp e.toMonoidHom)) = 1 :=
    (order_in_coordinates (q.comp ρ) e).trans (Nat.card_eq_one_iff_unique.mpr ⟨this,inferInstance⟩)
  exact (Nat.card_eq_one_iff_unique.mp eq).1

namespace Dihedral
variable {F D W : Type} [Field F] [NumberField F] [IsTotallyReal F] [DivisionRing D]
    [StarRing D] [Algebra F D] [AddCommGroup W] [Module D W]
    [FiniteDimensional D W]
    {B : QuaternionModel F D} {H : Form D W} {σ : F →+* ℝ} {e : W} {a : F}
    (sig : Signature H σ e a) (hd : B.definite) {m : ℕ} (dim : 3 + m = finrank D W)
local notation "L" => FiniteIsometries.groups B (sig.diagonal m)
local notation "δ" => FiniteIsometries.diagonal B (sig.diagonal m)
local notation "law" => PositiveNorms.model (QuadraticForms.reduced_norm F) hd σ
local notation "ρ" => isometryDiagonal sig law dim

set_option maxHeartbeats 2300000 in
theorem metaplectic_order (U : OpenSubgroup (L).H) (cp : IsCompact (U : Set (L).H))
    (mp : TheoremB.allPlacesC F) : Nat.card (MeasurableMeta (ρ)) = 2 := by
  have all := type_c_metaplectic (sig.diagonal m) σ hd
    (FiniteIsometries.from_affine_meta B _
      ((FiniteIsometries.Affine.metaplectic_iff_order _ _ _).mpr (mp.order _ _ _)))
  have sc := RealIsometries.signature_simply sig hd m
  have lc (τ : F →+* ℝ) : LocallyPathConnectedSpace (RealIsometries.points B (sig.diagonal m) τ) :=
    IsometryPath.locally_connected (B.localModel τ) (localDiagonal (sig.diagonal m) τ)
  exact (order_in_coordinates (δ) (sig.coordinates law dim).symm).trans
    (RealIsometries.metaplectic B (sig.diagonal m) sc lc all U cp)

end Dihedral
end
end ACSP.Arithmetic
