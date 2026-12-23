import ACSP.HurwitzBaseField

/-! # Binary basis of the coefficient space

For each point mass in turn list its multiples by a fixed basis of
the coefficient field. The first r coordinates are the coefficient
of the mass at zero in the same basis.
-/
namespace ACSP.Hurwitz.BaseField
open Words Machine Presentation BinaryMinor Module groupCohomology
noncomputable section

variable {k : Type} [Field k] [Algebra F k] {V : Rep.{0} k H}
    [Module F V] [IsScalarTower F k V] {d r : ℕ}
    (c : Basis (Fin r) F k) (b : Basis (Fin d) k V)

def pack : Fin r × Fin d ≃ Fin (d*r) :=
  (Equiv.prodComm _ _).trans finProdFinEquiv

def expanded : Basis (Fin (d*r)) F (binary V) :=
  (c.smulTower b).reindex pack

theorem expanded_apply (i : Fin r) (j : Fin d) :
    expanded c b (pack (i,j)) = c i • b j := by
  rw [expanded,Basis.reindex_apply,Equiv.symm_apply_apply]
  exact Basis.smulTower_apply c b _

theorem expanded_repr (x : V) (i : Fin r) (j : Fin d) :
    (expanded c b).repr x (pack (i,j)) = c.repr (b.repr x j) i := by
  rw [expanded,Basis.repr_reindex_apply,Equiv.symm_apply_apply]
  exact Basis.smulTower_repr c b _ _

theorem expanded_origin (hd : 0 < d) (hr : r ≤ d*r) (x : V) :
    originMap (expanded c b) hr x = c.equivFun (b.coord ⟨0,hd⟩ x) := by
  funext i
  change (expanded c b).repr x ⟨i.val,lt_of_lt_of_le i.isLt hr⟩ = c.repr (b.repr x ⟨0,hd⟩) i
  have e : (⟨i.val,lt_of_lt_of_le i.isLt hr⟩ : Fin (d*r)) = pack (i,⟨0,hd⟩) := by
    apply Fin.ext
    change i.val = i.val + r * 0
    simp
  rw [e]
  exact expanded_repr c b _ _ _

theorem coefficient_rank :
    (matrix (binary V) (expanded c b)).rank = r * (matrix V b).rank := by
  have e := finrank_eq_card_basis c
  rw [Fintype.card_fin] at e
  rw [matrix_degree V b,e]

theorem coefficient_zero (hd : 0 < d) (hr : r ≤ d*r) (x : V) :
    originMap (expanded c b) hr x = 0 ↔ b.coord ⟨0,hd⟩ x = 0 := by
  rw [expanded_origin c b hd hr]
  exact map_eq_zero_iff _ c.equivFun.injective

end
end ACSP.Hurwitz.BaseField
