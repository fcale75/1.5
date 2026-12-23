import ACSP.HurwitzNeighbourCandidates

/-!
# A spanning tree test for common unit neighbours

The first listed vertex is the root. Each later vertex must be
a common unit neighbour adjacent to an earlier vertex.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

namespace Tuple

def edge (p : Column) (q : Node) : Tuple :=
  add (add (prod (conj p.2.2) q.1) (prod (conj p.2.1) q.2)) (conj p.1)

def validNode (p : Column) (q : Node) : Bool :=
  decide (tr q.1 + norm q.2 = 0 ∧ norm (edge p q) = 1)

def adjacent (u v : Node) : Bool :=
  decide (norm (add (add v.1 (prod (conj u.2) v.2)) (conj u.1)) = 1)

def grows (p : Column) (seen : List Node) : List Node → Bool
  | [] => true
  | u :: us => validNode p u && seen.any (fun v => adjacent v u) && grows p (u::seen) us

def tree (p : Column) : List Node → Bool
  | [] => false
  | u :: us => validNode p u && grows p [u] us

theorem edge_val (p : Column) (q : Node) :
    val (edge p q) = inner (val p.1) (val p.2.1) (val p.2.2) (val q.1) (val q.2) 1 := by
  simp only [edge,value_add,value_prod,value_conj,inner,mul_one]

theorem valid_iff (p : Column) (q : Node) :
    validNode p q = true ↔
      (val q.1).re = -normSq (val q.2) / 2 ∧
      normSq (inner (val p.1) (val p.2.1) (val p.2.2) (val q.1) (val q.2) 1) = 1 := by
  rw [validNode,decide_eq_true_eq,← edge_val,← value_norm,← value_norm]
  have r := value_tr q.1
  constructor
  · rintro ⟨a,b⟩
    have e : (tr q.1 : ℚ) + norm q.2 = 0 := by exact_mod_cast a
    exact ⟨by linarith,by exact_mod_cast b⟩
  rintro ⟨a,b⟩
  have e : (tr q.1 : ℚ) + norm q.2 = 0 := by linarith
  exact ⟨by exact_mod_cast e,by exact_mod_cast b⟩

theorem adjacent_iff (u v : Node) :
    adjacent u v = true ↔ normSq (inner (val u.1) (val u.2) 1 (val v.1) (val v.2) 1) = 1 := by
  rw [adjacent,decide_eq_true_eq]
  have e := value_norm (add (add v.1 (prod (conj u.2) v.2)) (conj u.1))
  simp only [value_add,value_prod,value_conj] at e
  rw [inner,star_one,one_mul,mul_one,← e]
  norm_cast

end Tuple


end
end ACSP.Hurwitz.Arithmetic
