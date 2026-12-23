import ACSP.DepthLattice
import ACSP.DepthRestriction
import ACSP.LatticeTower
import ACSP.SubgroupTest

/-! # The local projection in a tower with the other levels fixed

B imposes the compact open condition away from the chosen place.
The initial subgroup U additionally imposes the integral condition there.
-/
namespace ACSP.Sp.Parameter.Depth
open Kernel Levels Arithmetic
noncomputable section
variable {S G k : Type} [Group S] [Group G] [Field k] [TopologicalSpace G]
    [IsTopologicalGroup G]
    {δ : S →* G} {U : OpenSubgroup G} {W : Subgroup G}
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {t : P}
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous Sp.symplectic_topology

structure Tower (δ : S →* G) (U : OpenSubgroup G) (I : Type) [Fintype I] [DecidableEq I]
    (O : Subring P) where
  dense : DenseRange δ
  compact : IsCompact (U : Set G)
  int : Integral O
  place : Detection.Factor (GroupSp I P) G
  cont : Continuous place.proj
  B : OpenSubgroup G
  whole : ∀ g, place.incl g ∈ B
  initial : ∀ g, g ∈ U ↔ g ∈ B ∧ place.proj g ∈ matrices O I

namespace Tower
variable (D : Tower δ U I O)
local notation "Π" => Arithmetic.p δ U
local notation "E₀" => GroupOf δ U

abbrev ambient := D.B.toSubgroup.comap (Π)

def localMap : D.ambient →* GroupSp I P :=
  D.place.proj.comp ((Π).comp D.ambient.subtype)

def atSubgroup (L : Subgroup (GroupSp I P)) :=
  D.B.toSubgroup ⊓ L.comap D.place.proj

def identify (L : Subgroup (GroupSp I P)) :
    L.comap D.localMap ≃ₜ* (D.atSubgroup L).comap (Π) where
  toFun x := ⟨x.val.val,x.val.property,x.property⟩
  invFun x := ⟨⟨x.val,x.property.1⟩,x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

omit [IsTopologicalGroup G] in
theorem base_eq : D.atSubgroup (matrices O I) = U.toSubgroup := by
  ext g
  exact (D.initial g).symm

theorem compact_base :
    IsCompact (D.localMap ⁻¹' (integralLevel O I D.int.isOpen : Set (GroupSp I P))) := by
  have h := Arithmetic.compact δ U D.compact
  have cp : CompactSpace ((D.atSubgroup (matrices O I)).comap (Π)) := by
    rw [D.base_eq]
    exact isCompact_iff_compactSpace.mp h
  exact isCompact_iff_compactSpace.mpr
    (D.identify (matrices O I)).symm.toHomeomorph.compactSpace

variable [T2Space G]

theorem onto : Function.Surjective D.localMap := by
  intro g
  obtain ⟨x,e⟩ := (properties δ U D.compact D.dense).1 (D.place.incl g)
  exact ⟨⟨x,Subgroup.mem_comap.mpr (e.symm ▸ D.whole g)⟩,
    (congrArg D.place.proj e).trans (D.place.left g)⟩

theorem projection : IsOpenMap D.localMap ∧ IsProperMap D.localMap :=
  (projection_properties (p := D.localMap) (D.cont.comp ((projection_continuous δ (cosetAction δ U)).comp continuous_subtype_val))
    D.onto.denseRange _ D.compact_base).2

theorem kernel_compact : CompactSpace D.localMap.ker :=
  isCompact_iff_compactSpace.mp (D.projection.2.isCompact_preimage
    (isCompact_singleton (x := (1 : GroupSp I P))))

def representation (k : Type) [Field k] :=
  adelicV k D.onto (ker_inner D.localMap)

theorem smooth (x : V D.localMap.ker k) :
    IsLocallyConstant (fun g => D.representation k g x) := by
  have := D.kernel_compact
  exact smooth_adelicV D.onto D.projection.1 x

end Tower
end
end ACSP.Sp.Parameter.Depth
