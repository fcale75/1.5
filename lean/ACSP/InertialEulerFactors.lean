import ACSP.InertialMonodromy
import ACSP.WildSwanTrace
import ACSP.LocalWeilWild
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Reverse

/-! # Euler polynomials and conductor of the local parameter at a division place -/
namespace ACSP.LocalInertia
open Matrix Module Monodromy
noncomputable section

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]

def inertiaColumns {G : Type} [Group G] (σ : G →* GL (Fin 2) ℂ) :
    G →* Module.End ℂ (Fin 2 → ℂ) where
  toFun g := toLin' (σ g).val
  map_one' := by rw [map_one,Units.val_one,toLin'_one]; rfl
  map_mul' g h := by rw [map_mul,Units.val_mul,toLin'_mul]; rfl

/-- The restriction to inertia of a two dimensional complex Weil–Deligne
parameter, with its monodromy operator and the Swan conductor of the wild part. -/
structure InertialData (K : Type) [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] where
  G : Type
  [group : Group G]
  [finite : Fintype G]
  quotient : inertia K →* G
  onto : Function.Surjective quotient
  σ : G →* GL (Fin 2) ℂ
  N : Module.End ℂ (Fin 2 → ℂ)
  nil : N.comp N = 0
  comm : ∀ g x, inertiaColumns σ g (N x) = N (inertiaColumns σ g x)
  swan : ℕ
  formula : WildSwan (σ.comp (quotient.comp (Subgroup.inclusion wild_inertia))) swan

attribute [local instance] InertialData.group InertialData.finite

namespace InertialData
variable (D : InertialData K)

def wildAction : wild K →* GL (Fin 2) ℂ :=
  D.σ.comp (D.quotient.comp (Subgroup.inclusion wild_inertia))

abbrev direct := Monodromy.space (inertiaColumns D.σ) D.N D.comm
abbrev dual := Monodromy.dualSpace (inertiaColumns D.σ) D.N

def dim := finrank ℂ D.direct
def conductor := 2 - D.dim + D.swan

theorem dim_le : D.dim ≤ 2 := by
  refine (space_bound (inertiaColumns D.σ) D.N D.comm).trans ?_
  rw [finrank_pi,Fintype.card_fin]

theorem tame (tr : ∀ w : wild K, (D.wildAction w).val.trace = 2) :
    D.conductor = 2 - D.dim := by
  have h : D.swan = 0 := by
    by_contra ne
    obtain ⟨g,hg⟩ := D.formula.trace_ne _ (Nat.pos_of_ne_zero ne)
    exact hg (tr g)
  rw [conductor,h,add_zero]

theorem dual_degree (T : Module.End ℂ D.dual) : T.charpoly.reverse.natDegree ≤ D.dim := by
  have h : T.charpoly.reverse.natDegree ≤ T.charpoly.natDegree :=
    Polynomial.natDegree_reflect_le.trans (by rw [max_self])
  rw [LinearMap.charpoly_natDegree] at h
  exact h.trans (dual_bound (inertiaColumns D.σ) D.N D.comm)

theorem direct_constant {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (T : Module.End ℂ W) : T.charpoly.reverse.coeff 0 = (1:ℂ) := by
  rw [Polynomial.coeff_zero_reverse]
  exact T.charpoly_monic

end InertialData
end
end ACSP.LocalInertia
