import ACSP.HurwitzLinearLevel
import ACSP.Discrete
import ACSP.Vanishing

/-! # Extending a level character to the compact open subgroup -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
open Sp FiniteModel FiniteModel.Blocks Inflation
variable {G : Type} [Group G]

open Sp.Parameter LevelSpace
variable {F : Type} [Field F] [Fintype F] {N : Subgroup H}
    {R : Reduction N G} {C : CentralQuotient F G}

open Levels Kernel CentralRestriction
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    {k : Type} [Field k] [CharP k 2]
    {L : LinearLift R C}

theorem linear_fg : Group.FG Linear := by
  let z := lifts.b ^ 3 * lifts.c
  let s : Set Linear := insert z (Set.range generatorLift)
  refine Group.fg_iff.mpr ⟨s,eq_top_iff.mpr ?_,(Set.finite_range _).insert _⟩
  intro x _
  apply linear_generation
  · intro y hy
    rcases hy with h|h
    · rw [show y = 1 from mat_inj h]
      exact Subgroup.one_mem _
    rw [show y = z from mat_inj (h.trans triangle_sign.symm)]
    exact Subgroup.subset_closure (Set.mem_insert z _)
  intro w
  exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_range_self w))

structure CompactLevel (L : LinearLift R C) (E : Type) [Group E] [TopologicalSpace E] where
  d : Linear →* E
  dense : DenseRange d
  cofinal : Cofinal d
  j : E →* C₃ × GroupSp (Fin 3) F
  open_ker : IsOpen (j.ker : Set E)
  extends_joint : ∀ x, j (d x) = L.joint x

namespace CompactLevel
variable (A : CompactLevel L E)

abbrev U := A.j.ker

def wordsAt : A.U.comap A.d →* N :=
  (L.q.comp (A.U.comap A.d).subtype).codRestrict N (by
    intro x
    have hx : x.val ∈ L.level := MonoidHom.mem_ker.mpr
      ((A.extends_joint _).symm.trans (MonoidHom.mem_ker.mp (show A.d x.val ∈ A.U from x.property)))
    exact (L.toLevel ⟨x.val,hx⟩).property)

def onDiscrete : LevelSpace.Space k N →ₗ[k] LevelSpace.Space k (A.U.comap A.d) where
  toFun f := f.comp A.wordsAt.toAdditive
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def extend : LevelSpace.Space k N →ₗ[k] Kernel.V A.U k :=
  let := linear_fg
  (discreteEquiv A.dense A.cofinal A.open_ker 2 (by decide)).symm.toLinearMap.comp A.onDiscrete

theorem eval_extend (f : LevelSpace.Space k N) (x : A.U.comap A.d) :
    (A.extend f).val (atLevel A.d A.U x) = f (.ofMul (A.wordsAt x)) := by
  let := linear_fg
  have e := (discreteEquiv A.dense A.cofinal A.open_ker 2 (by decide)).apply_symm_apply
    (A.onDiscrete f)
  exact DFunLike.congr_fun e (.ofMul x)

end CompactLevel

end
end ACSP.Hurwitz.Arithmetic
