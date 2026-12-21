import ACSP.SplitPairing

/-!
# Recovering the symplectic matrix continuously

Give the isometries the topology of pointwise convergence. Testing on
vectors with both rows equal to the same basis vector reads off every
column of the matrix. This also works for the inverse identification.
-/
namespace ACSP.Hermitian.RowModel
open Matrix Sp Topology
open scoped Matrix
variable {P D V I : Type*} [Field P] [Ring D] [StarRing D] [AddCommGroup V]
    [Module D V] [Fintype I] [DecidableEq I] {H : Form D V}
    (R : RowModel H P I) [TopologicalSpace P] [IsTopologicalRing P] [TopologicalSpace V]

theorem continuous_action (ci : Continuous R.rows.symm) :
    Continuous (fun g : GroupSp I P => ((R.action g).val : V → V)) := by
  apply continuous_pi
  intro x
  have ct : Continuous (fun g : GroupSp I P => g.val) := continuous_subtype_val
  exact ci.comp (continuous_pi fun i => ct.matrix_mulVec (continuous_const (y := R.rows x i)))

theorem embedding_action (c : Continuous R.rows) (ci : Continuous R.rows.symm) :
    IsEmbedding (fun g : GroupSp I P => ((R.action g).val : V → V)) := by
  let read := fun f : V → V => Matrix.of fun i j : I ⊕ I =>
    R.rows (f (R.twice (Pi.single j 1))) 0 i
  have cr : Continuous read := continuous_matrix fun i j =>
    (continuous_apply_apply 0 i).comp (c.comp (continuous_apply (R.twice (Pi.single j 1))))
  apply IsEmbedding.of_comp (R.continuous_action ci) cr
  have eq : read ∘ (fun g : GroupSp I P => ((R.action g).val : V → V)) = Subtype.val := by
    funext g
    ext i j
    change R.rows ((R.action g).val (R.twice (Pi.single j 1))) 0 i = g.val i j
    rw [action_rows,twice_row,act,mulVec_single_one]
    rfl
  rw [eq]
  exact IsEmbedding.subtypeVal

end ACSP.Hermitian.RowModel

namespace ACSP.SplitUnitary
open Matrix Sp Topology Module Hermitian
open scoped Matrix
variable {P D V I : Type*} [Field P] [Ring D] [AddCommGroup V] [Module D V]
    [Fintype I] [DecidableEq I] [TopologicalSpace P] [IsTopologicalRing P]
    [TopologicalSpace V] [TopologicalSpace D]
    (δ : D ≃+* Two P) (b : Basis I D V) (G : GL I P)

theorem rows_continuous (cd : Continuous δ) (cb : Continuous b.equivFun) :
    Continuous (rows δ b G) := by
  have ct (i j : Fin 2) : Continuous (fun x => block δ b x i j) :=
    continuous_pi fun l => (cd.comp ((continuous_apply l).comp cb)).matrix_elem i j
  apply continuous_pi
  intro i
  apply continuous_pi
  rintro (l|l)
  · exact (continuous_apply l).comp (ct i 0)
  exact (continuous_apply l).comp
    ((continuous_const (y := G.val)).matrix_mulVec (ct i 1))

theorem rows_inverse_continuous (cd : Continuous δ.symm) (cb : Continuous b.equivFun.symm) :
    Continuous (rows δ b G).symm := by
  have eq : (⇑(rows δ b G).symm) = unpack δ b G := by
    funext v
    apply (rows δ b G).injective
    rw [AddEquiv.apply_symm_apply]
    exact (unpack_row δ b G v).symm
  rw [eq]
  unfold unpack
  apply cb.comp
  apply continuous_pi
  intro l
  apply cd.comp
  apply continuous_matrix
  intro i j
  by_cases h : j = 0
  · simp only [of_apply,ite_eq_left h]
    exact continuous_apply_apply _ _
  simp only [of_apply,ite_eq_right h]
  exact (continuous_apply l).comp ((continuous_const (y := G.inv)).matrix_mulVec
    (show Continuous (fun v : Fin 2 → Vec I P => v i ∘ Sum.inr) from
      continuous_pi fun a => continuous_apply_apply i (Sum.inr a)))

variable [StarRing D] (H : Form D V)

theorem model_embedding (adj : ∀ a, δ (star a) = adjugate (δ a))
    (gram : ∀ i j, δ (H.h (b i) (b j)) = diagonalPair (G.val i j) (G.val j i))
    (cd : Continuous δ) (cdi : Continuous δ.symm)
    (cb : Continuous b.equivFun) (cbi : Continuous b.equivFun.symm) :
    IsEmbedding (fun g => (((model δ b G H adj gram).equiv g).val : V → V)) :=
  (model δ b G H adj gram).embedding_action (rows_continuous δ b G cd cb)
    (rows_inverse_continuous δ b G cdi cbi)

end ACSP.SplitUnitary
