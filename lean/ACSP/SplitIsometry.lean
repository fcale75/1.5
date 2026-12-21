import ACSP.LocalStabilizer
import ACSP.RowTopology
import ACSP.StandardRows
import ACSP.SymplecticLevel

/-! # Integral rows in a split quaternion algebra -/
namespace ACSP.Arithmetic.LocalIsometry
open Sp Sp.Parameter Matrix Topology Hermitian Hermitian.QuaternionModel SplitUnitary Module
noncomputable section
variable {P D I : Type} [Field P] [Ring D] [StarRing D] [Algebra P D]
    [Fintype I] [DecidableEq I] (B : QuaternionModel P D) (d : I → Pˣ)
    (δ : D ≃ₐ[P] Two P) (adj : ∀ x, δ (star x) = adjugate (δ x))
local notation "R" => B.standardRows d δ adj

def splitEquiv : GroupSp I P ≃* LocalIsometry B d :=
  (R).equiv.trans (model B d).symm

theorem split_rows (g : GroupSp I P) (x : I → D) (r : Fin 2) :
    (R).rows (act (splitEquiv B d δ adj g) x) r = Sp.act g ((R).rows x r) :=
  (R).action_rows g x r

variable (O : Subring P) (U : Set D)
    (units : ∀ i, (d i).val ∈ O ∧ (d i).inv ∈ O)
    (order : ∀ a, a ∈ U ↔ ∀ i j, δ a i j ∈ O)

include units order in
theorem integral_rows (x : I → D) :
    x ∈ vectors I U ↔ ∀ r, (R).rows x r ∈ Sp.Parameter.lattice O := by
  have l (i : I) (r : Fin 2) : (R).rows x r (.inl i) = δ (x i) r 0 :=
    row_left δ.toRingEquiv d x r i
  have h (i : I) (r : Fin 2) : (R).rows x r (.inr i) = (d i).val * δ (x i) r 1 :=
    row_right δ.toRingEquiv d x r i
  constructor
  · intro hx r j
    rcases j with i|i
    · rw [l]
      exact (order _).mp (hx i) r 0
    rw [h]
    exact O.mul_mem (units i).1 ((order _).mp (hx i) r 1)
  intro hx i
  apply (order _).mpr
  intro r j
  fin_cases j
  · exact (l i r) ▸ hx r (.inl i)
  change δ (x i) r 1 ∈ O
  have y := O.mul_mem (units i).2 (hx r (.inr i))
  rwa [h,← mul_assoc,(d i).inv_val,one_mul] at y

include units order in
theorem split_stabilizer (g : GroupSp I P) :
    splitEquiv B d δ adj g ∈ stabilizer B d U ↔ ∀ i j, g.val i j ∈ O := by
  have iff := integral_rows B d δ adj O U units order
  rw [matrix_lattice]
  constructor
  · intro hg x hx
    have h := (iff _).mp (hg.1 (x := (R).twice x) ((iff _).mpr
      (fun r => by rw [RowModel.twice_row]; exact hx))) 0
    rwa [split_rows,RowModel.twice_row] at h
  intro h
  constructor
  · intro x hx
    exact (iff _).mpr fun r => by rw [split_rows]; exact h ((iff x).mp hx r)
  rw [← map_inv]
  intro x hx
  apply (iff _).mpr
  intro r
  rw [split_rows]
  exact lattice_inv ((matrix_lattice O g).mpr h) _ ((iff x).mp hx r)

variable [TopologicalSpace P] [IsTopologicalRing P] [TopologicalSpace D] [IsTopologicalRing D]

def splitChart (cd : Continuous δ) (ci : Continuous δ.symm) :
    GroupSp I P ≃ₜ* LocalIsometry B d := by
  have emb : IsEmbedding (fun g : GroupSp I P => act (splitEquiv B d δ adj g)) := by
    apply model_embedding δ.toRingEquiv (Pi.basisFun D I) (gramMatrix d) (B.hermitian d)
      adj (B.split_gram d δ) cd ci
    · rw [Pi.basisFun_equivFun]
      exact continuous_id
    rw [Pi.basisFun_equivFun]
    exact continuous_id
  refine { splitEquiv B d δ adj with
    continuous_toFun := (inducing B d).continuous_iff.mpr emb.continuous
    continuous_invFun := ?_ }
  apply emb.isInducing.continuous_iff.mpr
  change Continuous (fun x => act (splitEquiv B d δ adj ((splitEquiv B d δ adj).symm x)))
  simp only [MulEquiv.apply_symm_apply]
  exact (inducing B d).continuous

end
end ACSP.Arithmetic.LocalIsometry
