import ACSP.ArithmeticLevel
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Extending a discrete character from any smaller compact level

Use the profinite topology on the initial lattice. Its open subgroups
inherit this topology, so no additional hypothesis on a finer level
is needed.
-/
namespace ACSP.Arithmetic
open Levels Kernel Topology
noncomputable section
variable {R G k : Type} [Group R] [Group G] [Field k] [TopologicalSpace G]
    [IsTopologicalGroup G] [TotallyDisconnectedSpace G] {ρ : R →* G} {U : OpenSubgroup G}

theorem cofinal_lattice (cp : IsCompact (U : Set G)) : Cofinal (atLattice ρ U) := by
  have : CompactSpace (level ρ U) := isCompact_iff_compactSpace.mp (compact ρ U cp)
  intro H fin
  let M : FiniteIndexNormalSubgroup (lattice ρ U) := { toSubgroup := H.normalCore }
  obtain ⟨V,op,one,sub⟩ := lattice_detects ρ U M
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one op one
  exact ⟨N,fun x hx => H.normalCore_le (sub x (hN hx))⟩

variable [Group.FG (lattice ρ U)] [CharP k 2]

theorem extend_level_character (cp : IsCompact (U : Set G)) {W : Subgroup G}
    (op : IsOpen (W : Set G)) (le : W ≤ U.toSubgroup)
    (χ : W.comap ρ →* Multiplicative k) :
    ∃ f : V (W.comap (p ρ U)) k, ∀ g : W.comap ρ,
      f.val ⟨j ρ U g.val,g.property⟩ = (χ g).toAdd := by
  let L := level ρ U
  let A := W.comap (p ρ U)
  let B := A.comap L.subtype
  have : CompactSpace (level ρ U) := isCompact_iff_compactSpace.mp (compact ρ U cp)
  have opB : IsOpen (B : Set L) :=
    (op.preimage (projection_continuous ρ _)).preimage continuous_subtype_val
  let r : B.comap (atLattice ρ U) →* W.comap ρ :=
    { toFun g := ⟨g.val.val,g.property⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  obtain ⟨f,h⟩ := discrete_surjective (lattice_dense ρ U) (cofinal_lattice cp) opB 2
    (by decide) (MonoidHom.toAdditiveLeft (χ.comp r))
  let ι : A →* B :=
    { toFun x := ⟨⟨x.val,le x.property⟩,x.property⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  have ct : Continuous ι := (continuous_subtype_val.subtype_mk _).subtype_mk _
  refine ⟨⟨f.val ∘ ι,fun x y => by simp only [Function.comp_apply,map_mul,f.property.1],
    f.property.2.comp_continuous ct⟩,fun g => ?_⟩
  let x : B.comap (atLattice ρ U) := ⟨⟨g.val,le g.property⟩,g.property⟩
  exact DFunLike.congr_fun h (Additive.ofMul x)

end
end ACSP.Arithmetic
