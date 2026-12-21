import ACSP.MatrixPowerLevels
import ACSP.OddProductRoot

/-!
# Principal congruence levels at a single odd place

Take the image of the initial compact open under projection to the
specified symplectic factor. This fixes the other levels once and for
all. Compute membership in a discrete group at level n by its matrix.
-/
namespace ACSP.Arithmetic.OddProduct
open Matrix Sp Levels
noncomputable section
variable {G I J : Type} [Group G] [TopologicalSpace G] [Fintype I] [DecidableEq I]
    {P : J → Type} [∀ j, NontriviallyNormedField (P j)]
    {U : OpenSubgroup G}

theorem symplectic_topology {Q : Type} [NontriviallyNormedField Q] :
    IsTopologicalGroup (GroupSp I Q) where
  continuous_inv := by
    apply Continuous.subtype_mk
    exact (continuous_const.matrix_mul continuous_subtype_val.matrix_transpose).matrix_mul
      continuous_const

attribute [local instance] symplectic_topology

variable (B : OddProduct U I P) (v : J)

abbrev K := ((B.π v).comp U.toSubgroup.subtype).range

def w : U.toSubgroup →* B.K v :=
  ((B.π v).comp U.toSubgroup.subtype).rangeRestrict

theorem continuous_w (ct : Continuous (B.π v)) : Continuous (B.w v) :=
  (ct.comp continuous_subtype_val).subtype_mk _

theorem onto_w : Function.Surjective (B.w v) :=
  MonoidHom.rangeRestrict_surjective _

theorem fixed_outside : outside U (B.w v) ≤ (B.π v).ker := by
  rintro _ ⟨a,ha,rfl⟩
  exact congrArg Subtype.val (MonoidHom.mem_ker.mp ha)

theorem two_le : B.two ≤ outside U (B.w v) := by
  intro g hg
  exact ⟨⟨g,B.le hg⟩,MonoidHom.mem_ker.mpr (Subtype.ext (B.ker v hg)),rfl⟩

structure Local (B : OddProduct U I P) (v : J) where
  cont : Continuous (B.π v)
  bounded : ∀ g : U.toSubgroup, ∀ i j, ‖(B.π v g.val).val i j‖ ≤ 1
  u : P v
  nz : u ≠ 0
  small : ‖u‖ < 1

namespace Local
variable {B v} (L : B.Local v)

include L in
theorem integral : Principal.integral (B.K v) := by
  rintro ⟨_,g,rfl⟩
  exact L.bounded g

variable [∀ j, IsUltrametricDist (P j)]

def levels : Chain (B.K v) := Principal.powers L.integral L.u L.nz L.small

variable {R : Type} [Group R] [IsTopologicalGroup G] [TotallyDisconnectedSpace G]
    (ρ : R →* G) (cp : IsCompact (U : Set G))

theorem member (g : lattice ρ U) (n : ℕ) :
    g ∈ GroupAt (inclusion (lattice ρ U)) (atPlace ρ U cp (B.w v))
      (OrderDual.toDual (L.levels.U n)) ↔
    ∀ i j, ‖(B.π v (ρ g.val)).val i j -
      (1 : Matrix (I ⊕ I) (I ⊕ I) (P v)) i j‖ ≤ ‖L.u‖^n := by
  change B.w v (congruence ρ U cp (inclusion _ g)) ∈ L.levels.U n ↔ _
  rw [congruence_apply]
  rfl

end Local
end
end ACSP.Arithmetic.OddProduct
