import ACSP.LatticeTower
import ACSP.PowerLevels
import ACSP.OddInjection

/-!
# The cohomology tower varying one local level

On the initial compact open subgroup U let w be projection onto the
compact subgroup at the place being varied. Its kernel consists of
all the fixed factors. The cohomology of the tower is the character
space of the inverse image of these factors in the arithmetic completion.
-/
namespace ACSP.Arithmetic
open Topology Levels Kernel
noncomputable section

variable {R G K : Type} [Group R] [Group G] [Group K] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    (ρ : R →* G) (U : OpenSubgroup G) (cp : IsCompact (U : Set G))
    (w : U.toSubgroup →* K)

def outside : Subgroup G := w.ker.map U.toSubgroup.subtype

omit [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G] in
theorem outside_le : outside U w ≤ U.toSubgroup := by
  rintro _ ⟨a,_,rfl⟩
  exact a.property

omit [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G] in
theorem mem_outside (x : U.toSubgroup) : x.val ∈ outside U w ↔ w x = 1 := by
  constructor
  · rintro ⟨a,ha,h⟩
    exact (show a = x from Subtype.ext h) ▸ MonoidHom.mem_ker.mp ha
  · exact fun h => ⟨x,h,rfl⟩

def atPlace : Hat (lattice ρ U) →* K := w.comp (congruence ρ U cp)

def fixedEquiv : (atPlace ρ U cp w).ker ≃ₜ* (outside U w).comap (p ρ U) where
  toFun z := ⟨(latticeEquiv ρ U cp z.val).val,by
    rw [Subgroup.mem_comap,comparison,mem_outside]
    exact z.property⟩
  invFun g :=
    let x : level ρ U := ⟨g.val,outside_le U w g.property⟩
    ⟨(latticeEquiv ρ U cp).symm x,by
      rw [MonoidHom.mem_ker]
      change w (congruence ρ U cp _) = 1
      rw [← mem_outside,← comparison,ContinuousMulEquiv.apply_symm_apply]
      exact g.property⟩
  left_inv z := Subtype.ext ((latticeEquiv ρ U cp).symm_apply_apply _)
  right_inv g := Subtype.ext (congrArg (fun t : level ρ U => t.val)
    ((latticeEquiv ρ U cp).apply_symm_apply _))
  map_mul' z t := Subtype.ext (congrArg (fun a : level ρ U => a.val)
    (map_mul (latticeEquiv ρ U cp) z.val t.val))
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp ((latticeEquiv ρ U cp).continuous.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (latticeEquiv ρ U cp).symm.continuous.comp (continuous_subtype_val.subtype_mk _)

variable [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    (dense : DenseRange ρ) (cont : Continuous w) (surj : Function.Surjective w)
    (k : Type) [Field k] [CharP k 2]

abbrev PlaceHOne (S : Chain K) := S.Cohomology (inclusion (lattice ρ U)) (atPlace ρ U cp w) k

include dense cont surj in
omit [T2Space G] [IsTopologicalGroup K] in
theorem atPlace_open : IsOpenMap (atPlace ρ U cp w) := by
  have c : Continuous (atPlace ρ U cp w) := cont.comp (congruence_continuous ρ U cp)
  have onto : Function.Surjective (atPlace ρ U cp w) := surj.comp (congruence_onto ρ U cp dense)
  exact open_of_quotient (c.isClosedMap.isQuotientMap c onto)

def place_tower [Group.FG (lattice ρ U)] (S : Chain K) (dense : DenseRange ρ)
    (cont : Continuous w) (surj : Function.Surjective w) :
    PlaceHOne ρ U cp w k S ≃ₗ[k] V ((outside U w).comap (p ρ U)) k :=
  letI : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.mp cp
  letI : CompactSpace K := surj.compactSpace cont
  (S.degree_one _ _ k (inclusion_dense _) (inclusion_cofinal _)
    (cont.comp (congruence_continuous ρ U cp)) (atPlace_open ρ U cp w dense cont surj)).trans
      (pull k (fixedEquiv ρ U cp w).symm)

end
end ACSP.Arithmetic
