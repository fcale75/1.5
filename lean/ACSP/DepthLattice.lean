import ACSP.ExtendLattice
import ACSP.DegreeOne

/-! # Degree one at an open subgroup of the initial arithmetic level -/
namespace ACSP.Sp.Parameter.Depth
open Kernel Levels Arithmetic
noncomputable section
variable {S G k : Type} [Group S] [Group G] [Field k] [TopologicalSpace G]
    [IsTopologicalGroup G] [TotallyDisconnectedSpace G]
    {δ : S →* G} {U : OpenSubgroup G} {W : Subgroup G}

abbrev Cohom (D : Type) [Group D] (k : Type) [Field k] :=
  ↥(groupCohomology.H1 (Rep.trivial k D k))

def cohomHom (D : Type) [Group D] (k : Type) [Field k] :
    Cohom D k ≃ₗ[k] (Additive D →+ k) :=
  (groupCohomology.H1IsoOfIsTrivial (Rep.trivial k D k)).toLinearEquiv

theorem finite_cohom (D : Type) [Group D] [Group.FG D] (k : Type) [Field k] :
    FiniteDimensional k (Cohom D k) := by
  obtain ⟨s,gen,fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG D)
  have := fin.to_subtype
  let l : (Additive D →+ k) →ₗ[k] (s → k) :=
    { toFun f x := f (Additive.ofMul x.val)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have inj : Function.Injective l := by
    apply (injective_iff_map_eq_zero l).mpr
    intro f h
    let a := AddMonoidHom.toMultiplicativeRight f
    have sub : Subgroup.closure s ≤ a.ker := by
      apply (Subgroup.closure_le _).mpr
      exact fun x hx => MonoidHom.mem_ker.mpr
        (congrArg Multiplicative.ofAdd (congrFun h ⟨x,hx⟩))
    apply AddMonoidHom.ext
    intro x
    exact MonoidHom.mem_ker.mp (sub (show x.toMul ∈ Subgroup.closure s by rw [gen]; trivial))
  exact Module.Finite.of_injective (l.comp (cohomHom D k).toLinearMap)
    (inj.comp (cohomHom D k).injective)

variable [Group.FG (Arithmetic.lattice δ U)] (cp : IsCompact (U : Set G))
    (op : IsOpen (W : Set G)) (le : W ≤ U.toSubgroup)

include cp op le in
omit [TotallyDisconnectedSpace G] in
theorem finite_level :
    FiniteDimensional k (Cohom (W.comap δ) k) := by
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.mp cp
  let L := W.comap U.toSubgroup.subtype
  have : Finite (U.toSubgroup ⧸ L) :=
    L.quotient_finite_of_isOpen (op.preimage continuous_subtype_val)
  have : L.FiniteIndex := L.finiteIndex_of_finite_quotient
  let D := L.comap (atLevel δ U.toSubgroup)
  let a : D →* W.comap δ :=
    { toFun x := ⟨x.val.val,x.property⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  have : Group.FG (W.comap δ) := Group.fg_of_surjective (f := a)
    (fun x => ⟨⟨⟨x.val,le x.property⟩,x.property⟩,rfl⟩)
  exact finite_cohom _ k

include cp op le in
def arithmetic_equiv [CharP k 2] :
    Cohom (W.comap δ) k ≃ₗ[k] V (W.comap (Arithmetic.p δ U)) k := by
  let T := W.comap (Arithmetic.p δ U)
  have o : IsOpen (T : Set (GroupOf δ U)) := op.preimage (projection_continuous _ _)
  have bij : Function.Bijective (discrete (j δ U) T k) := by
    refine ⟨discrete_injective (rational_dense _ _) o,fun χ => ?_⟩
    obtain ⟨f,e⟩ := extend_level_character (ρ := δ) cp op le
      (AddMonoidHom.toMultiplicativeRight χ)
    exact ⟨f,AddMonoidHom.ext (fun x => e x.toMul)⟩
  exact (cohomHom _ k).trans (LinearEquiv.ofBijective _ bij).symm

end
end ACSP.Sp.Parameter.Depth
