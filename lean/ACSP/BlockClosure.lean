import ACSP.BlockPosition
import ACSP.RestrictedFactor

/-!
# The plane in the adelic closure

Fixing the complementary subspace is a closed condition. Thus the
projection of the adelic closure of the rational plane lies in the
local plane. For the reverse inclusion we use strong approximation.
-/
namespace ACSP.Hermitian.QuaternionModel.Place
open Sp Module SplitUnitary Topology Matrix Detection Arithmetic
open scoped Matrix Matrix.Norms.Operator
noncomputable section

variable {F D P I J : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (d : I ⊕ J → Fˣ) [NontriviallyNormedField P] [CharZero P] (v : Place B P)

theorem splitBlock_range (g : GroupSp (I ⊕ J) P) :
    g ∈ (v.splitBlock d).range ↔ FixesComplement ((v.rowsAt d).equiv g) := by
  constructor
  · rintro ⟨a,rfl⟩
    rw [splitBlock_apply]
    intro x hx
    funext k
    cases k with
    | inr k => rfl
    | inl k =>
      change ((v.rowsAt (d ∘ Sum.inl)).equiv a).val (x ∘ Sum.inl) k = (x ∘ Sum.inl) k
      rw [hx,map_zero]
  intro fix
  obtain ⟨a,h⟩ := fix.mem
  refine ⟨(v.rowsAt (d ∘ Sum.inl)).equiv.symm a,(v.rowsAt d).equiv.injective ?_⟩
  rw [splitBlock_apply]
  exact (congrArg ((B.localModel v.σ).block (localDiagonal d v.σ))
    ((v.rowsAt (d ∘ Sum.inl)).equiv.apply_symm_apply a)).trans h

theorem block_closed : IsClosed ((v.splitBlock d).range : Set (GroupSp (I ⊕ J) P)) := by
  let := matrixNorm v.δ
  let V := I ⊕ J → B.Local v.σ
  have eq : ((v.splitBlock d).range : Set (GroupSp (I ⊕ J) P)) =
      ⋂ (x : V) (_ : x ∘ Sum.inl = 0), {g | ((v.rowsAt d).equiv g).val x = x} := by
    ext g
    simp only [Set.mem_iInter,Set.mem_ofPred_eq,SetLike.mem_coe,splitBlock_range,FixesComplement]
    rfl
  rw [eq]
  exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_eq
    ((continuous_apply x).comp (v.action_embedding d).continuous) continuous_const

variable {d} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {ρ : (B.hermitian d).group →* G} {w : Factor (GroupSp (I ⊕ J) P) G}

theorem project_block (emb : IsEmbedding w.incl) (ct : Continuous w.part)
    (atRat : ∀ g, w.proj (ρ g) = v.splitMap d g) :
    ∀ y : adelic ρ (B.block d).range, w.proj y.val ∈ (v.splitBlock d).range := by
  apply w.project_closure ρ (B.block d).range emb ct (v.block_closed d)
  rintro _ ⟨g,rfl⟩
  rw [atRat,splitMap_block]
  exact ⟨_,rfl⟩

end
end ACSP.Hermitian.QuaternionModel.Place
