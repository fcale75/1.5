import ACSP.HurwitzDenseProduct
import ACSP.ExtendLattice
import ACSP.Away
import ACSP.CentralAfterInverting
import ACSP.ShearFixed

/-! # The compact open defining the Hurwitz lattice

Work in the full arithmetic completion. Its open subgroup over U
is the profinite completion of the lattice. The coordinate at p
is the integral symplectic group, while the cubic character comes
from the remaining factors.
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
    {B : Type}
    [Group B] [TopologicalSpace B] [T2Space B] {L : LinearLift R C}


open ACSP.Arithmetic Detection
variable {S Y : Type} [Group S] [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    [T2Space Y] [TotallyDisconnectedSpace Y] {ρ : S →* Y} {U : OpenSubgroup Y}
local notation "Λ" => ACSP.Arithmetic.lattice ρ U
local notation "Π" => ACSP.Arithmetic.p ρ U

structure AdelicLevel (L : LinearLift R C) (ρ : S →* Y) (U : OpenSubgroup Y)
    (B : Type) [Group B] [TopologicalSpace B] where
  dense : DenseRange ρ
  cp : IsCompact (U : Set Y)
  integral : Linear ≃* ACSP.Arithmetic.lattice ρ U
  pair : U.toSubgroup ≃ₜ* (CompactSp p × B)
  place : Detection.Factor (GroupSp (Fin 3) ℚ_[p]) Y
  cont : Continuous place.incl
  pure : ∀ (x : U.toSubgroup) (g : CompactSp p), pair x = (g,1) →
    x.val = place.incl (embed p g)
  δ : B →* C₃
  ct : Continuous δ
  residues : ∀ x, let y := pair (atLevel ρ U.toSubgroup (integral x))
                  (δ y.2,reduce p y.1) = L.joint x

namespace AdelicLevel
variable (M : AdelicLevel L ρ U B)
local notation "E₀" => ACSP.Arithmetic.level ρ U

def inclusion : Linear →* E₀ := (atLattice ρ U).comp M.integral.toMonoidHom

omit [T2Space B] [T2Space Y] [TotallyDisconnectedSpace Y] in
theorem inclusion_dense : DenseRange M.inclusion := by
  intro x
  apply closure_mono _ (lattice_dense ρ U x)
  rintro _ ⟨z,rfl⟩
  obtain ⟨g,rfl⟩ := M.integral.surjective z
  exact ⟨g,rfl⟩

omit [T2Space B] [T2Space Y] in
theorem inclusion_cofinal : Cofinal M.inclusion := by
  intro H fin
  have index : (H.map M.integral.toMonoidHom).FiniteIndex := by
    apply Subgroup.finiteIndex_iff.mpr
    exact (H.index_map_equiv M.integral).trans_ne fin.index_ne_zero
  obtain ⟨W,hW⟩ := cofinal_lattice (ρ := ρ) M.cp _ index
  refine ⟨W,?_⟩
  intro x hx
  obtain ⟨z,hz,e⟩ := hW (show M.integral x ∈
    W.toOpenSubgroup.toSubgroup.comap (atLattice ρ U) from hx)
  exact M.integral.injective e ▸ hz

include M in
omit [T2Space B] [T2Space Y] [TotallyDisconnectedSpace Y] in
theorem level_compact : CompactSpace E₀ :=
  isCompact_iff_compactSpace.mp (ACSP.Arithmetic.compact ρ U M.cp)

end AdelicLevel

end
end ACSP.Hurwitz.Arithmetic
