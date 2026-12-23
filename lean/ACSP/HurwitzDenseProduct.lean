import ACSP.HurwitzCompactSymplectic

/-! # The restriction construction for the actual profinite completion

It suffices to give a dense congruence representation of the integral
matrices, with the specified two residues.
-/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
open Sp FiniteModel FiniteModel.Blocks Inflation
variable {G : Type} [Group G]

open Sp.Parameter LevelSpace Levels Kernel CentralRestriction ACSP.Hurwitz.Integral Topology Filter
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
variable {p : ℕ} [Fact p.Prime] {N : Subgroup H}
    {R : Reduction N G} {C : CentralQuotient (ZMod p) G}
    {E B : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [Group B] [TopologicalSpace B] [T2Space B] {L : LinearLift R C}
    {A : CompactLevel L E}

attribute [local instance] ACSP.Hurwitz.Integral.topological ACSP.Hurwitz.Integral.compact
  ACSP.Hurwitz.Integral.disconnected

structure DenseProduct (L : LinearLift R C) (B : Type) [Group B] [TopologicalSpace B] where
  d : Linear →* CompactSp p × B
  dense : DenseRange d
  δ : B →* C₃
  cont : Continuous δ
  joint : ∀ x, (δ (d x).2,reduce p (d x).1) = L.joint x

namespace DenseProduct
variable [IsTopologicalGroup B] [CompactSpace B] [TotallyDisconnectedSpace B]
    (D : DenseProduct L B)

def pair : CompactSp p × B →* C₃ × GroupSp (Fin 3) (ZMod p) :=
  (D.δ.comp (MonoidHom.snd _ _)).prod ((reduce p).comp (MonoidHom.fst _ _))

omit [T2Space B] [IsTopologicalGroup B] [CompactSpace B] [TotallyDisconnectedSpace B] in
theorem continuous_pair : Continuous D.pair :=
  (D.cont.comp continuous_snd).prodMk ((continuous_reduce p).comp continuous_fst)

def completion : CompactLevel L (Hat Linear) where
  d := inclusion Linear
  dense := inclusion_dense Linear
  cofinal := inclusion_cofinal Linear
  j := D.pair.comp (hatMap D.d)
  open_ker := (isOpen_discrete {1}).preimage (D.continuous_pair.comp (hatMap_continuous D.d))
  extends_joint x := by rw [MonoidHom.comp_apply,hatMap_apply]; exact D.joint x

def projection : ProductProjection D.completion B where
  π := hatMap D.d
  ct := hatMap_continuous D.d
  onto := hatMap_onto D.d D.dense
  δ := D.δ
  residues _ := rfl

end DenseProduct

end
end ACSP.Hurwitz.Arithmetic
