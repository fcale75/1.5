import ACSP.AmbientPlane

/-!
# The split and division factors acting on the last coordinate

The two groups use the same prime in each local identification. Compatibility
of the two actions and of rational points can be checked separately at each prime.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D K A : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Field K] [NormedDivisionRing A] [StarRing A] [Algebra K A]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {r : Ramified B K A}
    {t m n ℓ : ℕ} [Fact t.Prime] [Fact m.Prime] [Fact n.Prime] [Fact ℓ.Prime]
    {L M : LocalGroups (HeightOneSpectrum (𝓞 F))}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

structure PlaneCoordinates (r : Ramified B K A) (Y : AmbientPlane B d M)
    (P : LocalGroups.LocalNorms (F := F) L) where
  axis : LocalGroups.Axis P.norms M
  points : LocalGroups.Points B P.norms
  point : ∀ v u, Y.loc v (B.axis d 2 u) = axis.a v (P.norms.coordinate v (points.normOne u))
  w : Pl
  over : (r.p : 𝓞 F) ∈ w.asIdeal
  line : Aˣ ≃ₜ* L.G w
  norm : ∀ u, P.norms.n w (line (Unitary.toUnits u)) = 1
  group : r.group d ≃* M.G w
  atDivision : ∀ u, axis.a w ⟨line (Unitary.toUnits u),norm u⟩ = group (r.line d u)

namespace PlaneCoordinates
variable {Y : AmbientPlane B d M} {P : LocalGroups.LocalNorms (F := F) L}
    (C : PlaneCoordinates r Y P)

def division : Factor (r.group d) M.H where
  incl := (M.factor C.w).incl.comp C.group.toMonoidHom
  proj := C.group.symm.toMonoidHom.comp (M.factor C.w).proj
  left x := by
    change C.group.symm ((M.factor C.w).proj ((M.factor C.w).incl (C.group x))) = x
    rw [(M.factor C.w).left,MulEquiv.symm_apply_apply]
  apart x y h := (M.factor C.w).apart (C.group x) y
    ((map_eq_one_iff C.group.symm C.group.symm.injective).mp h)

theorem part : C.division.part = (M.factor C.w).part := by
  apply MonoidHom.ext
  intro x
  change (M.factor C.w).incl (C.group (C.group.symm ((M.factor C.w).proj x))) = _
  rw [MulEquiv.apply_symm_apply]
  rfl

theorem range : C.division.incl.range = (M.factor C.w).incl.range := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨C.group y,rfl⟩
  rintro ⟨y,rfl⟩
  obtain ⟨z,rfl⟩ := C.group.surjective y
  exact ⟨z,rfl⟩

def units : L.Place Aˣ := ⟨C.w,C.line⟩

def localLine : unitary A →* L.G C.w :=
  C.line.toMulEquiv.toMonoidHom.comp Unitary.toUnits

def idiv : unitary A →* P.norms.ν.ker := P.norms.single C.localLine C.norm

theorem continuous_idiv : Continuous C.idiv :=
  P.norms.continuous_single C.localLine C.norm (C.line.continuous.comp
    (Units.isEmbedding_val₀.isInducing.continuous_iff.mpr continuous_subtype_val))

theorem axis_div (u : unitary A) :
    C.division.incl (r.line d u) = C.axis.action (C.idiv u) := by
  refine Eq.trans ?_ (C.axis.single C.localLine C.norm u).symm
  change (M.factor C.w).incl (C.group (r.line d u)) =
    (M.factor C.w).incl (C.axis.a C.w ⟨C.line (Unitary.toUnits u),C.norm u⟩)
  rw [C.atDivision]

theorem rational (u : unitary D) :
    Y.diagonal (B.axis d 2 u) = C.axis.action (C.points.normOne u) := by
  apply RestrictedProduct.ext
  exact fun v => C.point v u

end PlaneCoordinates
end
end ACSP.Arithmetic
