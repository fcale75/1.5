import ACSP.DihedralPlaneSign

/-! # Finite geometry theorem conditional on the affine action and the summand sign -/
namespace ACSP.Arithmetic.Dihedral
open Hermitian Hermitian.Trace Module Kernel Topology
noncomputable section
variable {E V : Type} [DivisionRing E] [StarRing E] [AddCommGroup V] [Module E V]
    (H : Form E V) (L J : Submodule E V)
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ρ : H.group →* G) (U : OpenSubgroup G)
variable {F : Type} [Field F] [Algebra F E] (σ : F →+* ℝ)
    (κ : (p ρ U).ker →* ℤˣ)
local notation "K" => subspaceKernel H ρ U
variable (k : Type) [Field k]

def ActionsOnDisjoint : Prop :=
  ∀ L J : Submodule E V, RationalSpace H σ L → RationalSpace H σ J →
    Separated H σ L J → Nonempty (ReflectedAction κ (K L) (K J) k)

variable (lc : IsLocallyConstant κ) (summand : SummandSign H ρ U σ κ)
    (actions : ActionsOnDisjoint H ρ U σ κ k)
    (r : ℕ) [Fact r.Prime] [Fact (2 < r)] [CharP k r]

include lc summand actions in
theorem distinguish_disjoint (l : RationalSpace H σ L) (j : RationalSpace H σ J)
    (sep : Separated H σ L J) : Distinguishes r κ (K L) (K J) := by
  obtain ⟨d⟩ := actions L J l j sep
  exact d.images r lc (summand L l) (summand J j)

variable [FiniteDimensional E V] (B : QuaternionModel F E) {u : V} {a : F}

include lc summand actions in
theorem hyperplane_criterion (defi : B.definite) (sig : QuaternionModel.Signature H σ u a)
    (size : 4 ≤ finrank E V) (l : finrank E L = 1) (j : finrank E J = 1)
    (left : PositiveOn H σ L) (right : PositiveOn H σ J) :
    Separated H σ L J ↔ Distinguishes r κ (K L) (K J) :=
  ⟨distinguish_disjoint H L J ρ U σ κ k lc summand actions r
    (line_space (by omega) left l) (line_space (by omega) right j),
    only_disjoint H L J ρ U σ κ B r summand defi sig size l j⟩

end
end ACSP.Arithmetic.Dihedral
