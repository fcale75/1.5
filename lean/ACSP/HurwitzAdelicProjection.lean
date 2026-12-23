import ACSP.HurwitzAdelicLevel

/-! # The projection from the completed lattice to the two compact factors -/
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
    {B : Type}
    [Group B] [TopologicalSpace B] [T2Space B] {L : LinearLift R C}


open ACSP.Arithmetic Detection
variable {S Y : Type} [Group S] [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    [T2Space Y] [TotallyDisconnectedSpace Y] {ρ : S →* Y} {U : OpenSubgroup Y}
local notation "Λ" => ACSP.Arithmetic.lattice ρ U
local notation "Π" => ACSP.Arithmetic.p ρ U

namespace AdelicLevel
variable (M : AdelicLevel L ρ U B)
local notation "E₀" => ACSP.Arithmetic.level ρ U

def toOpen (ρ : S →* Y) (U : OpenSubgroup Y) : ACSP.Arithmetic.level ρ U →* U.toSubgroup :=
  atLevel (ACSP.Arithmetic.p ρ U) U.toSubgroup

def product : E₀ →* CompactSp p × B :=
  M.pair.toMulEquiv.toMonoidHom.comp (toOpen ρ U)

omit [T2Space B] [T2Space Y] [TotallyDisconnectedSpace Y] in
theorem continuous_product : Continuous M.product :=
  M.pair.continuous.comp (((projection_continuous ρ _).comp continuous_subtype_val).subtype_mk _)

omit [T2Space B] [TotallyDisconnectedSpace Y] in
theorem product_onto : Function.Surjective M.product := by
  intro y
  obtain ⟨z,rfl⟩ := M.pair.surjective y
  obtain ⟨w,h⟩ := (properties ρ U M.cp M.dense).1 z.val
  have hw : w ∈ E₀ := by
    change (ACSP.Arithmetic.p ρ U) w ∈ U
    rw [h]; exact z.property
  exact ⟨⟨w,hw⟩,congrArg M.pair (Subtype.ext h)⟩

def finite : E₀ →* C₃ × GroupSp (Fin 3) (ZMod p) :=
  (M.δ.comp ((MonoidHom.snd _ _).comp M.product)).prod
    ((reduce p).comp ((MonoidHom.fst _ _).comp M.product))

omit [T2Space B] [T2Space Y] [TotallyDisconnectedSpace Y] in
theorem continuous_finite : Continuous M.finite :=
  (M.ct.comp M.continuous_product.snd).prodMk
    ((continuous_reduce p).comp M.continuous_product.fst)

def completed : CompactLevel L E₀ where
  d := M.inclusion
  dense := M.inclusion_dense
  cofinal := M.inclusion_cofinal
  j := M.finite
  open_ker := (isOpen_discrete {1}).preimage M.continuous_finite
  extends_joint x := M.residues x

def projection : ProductProjection M.completed B where
  π := M.product
  ct := M.continuous_product
  onto := M.product_onto
  δ := M.δ
  residues _ := rfl

end AdelicLevel

end
end ACSP.Hurwitz.Arithmetic
