import ACSP.ReplaceFactor
import ACSP.BorelMetaplectic
import ACSP.HigherRankCSP

/-! # Cocycles on a product with one perfect factor -/
namespace ACSP.Kernel
open ACSP.Detection Topology
noncomputable section
variable {R G L : Type} [Group R] [Group G] [Group L]

variable (v : Factor L G) (b : G × G → Circle)
    (coc : ∀ x y z, b (x,y) + b (x*y,z) = b (y,z) + b (x,y*z))

include coc
theorem commute_cocycle [Group.IsPerfect L] (a : G) (ha : v.proj a = 1) (x : L) :
    b (v.incl x,a) = b (a,v.incl x) := by
  let d := fun y => b (v.incl y,a) - b (a,v.incl y)
  have add (y z : L) : d (y*z) = d y + d z := by
    have e := coc (v.incl y) (v.incl z) a
    have f := coc (v.incl y) a (v.incl z)
    have h := coc a (v.incl y) (v.incl z)
    rw [(v.apart z a ha).eq] at e
    rw [(v.apart y a ha).eq] at f
    unfold d
    rw [map_mul]
    rw [eq_sub_of_add_eq' e,eq_sub_of_add_eq h.symm]
    rw [eq_sub_of_add_eq' f.symm]
    abel
  let χ := MonoidHom.mk' (fun y => Multiplicative.ofAdd (d y))
    (fun y z => congrArg Multiplicative.ofAdd (add y z))
  have h : χ x = 1 := Abelianization.commutator_subset_ker χ Group.IsPerfect.mem_commutator
  exact sub_eq_zero.mp (congrArg Multiplicative.toAdd h)

theorem product_cocycle {a c y z : G} (comm : Commute c y) (sym : b (c,y) = b (y,c)) :
    b (a*c,y*z) = b (a,y) + b (c,z) + b (a*y,c*z) - b (a,c) - b (y,z) := by
  have e := coc a c (y*z)
  have f := coc c y z
  have g := coc y c z
  have h := coc a y (c*z)
  rw [comm.eq,sym] at f
  rw [← mul_assoc c,comm.eq,mul_assoc] at e
  rw [eq_sub_of_add_eq' e,eq_sub_of_add_eq' f.symm,eq_sub_of_add_eq' g,eq_sub_of_add_eq' h.symm]
  abel

omit coc in
theorem factor_section [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace L]
    (inc : Continuous v.incl) (pr : Continuous v.proj) [v.incl.range.Normal] :
    ∃ s : G ⧸ v.incl.range →* G, Continuous s ∧
      ∀ x, s (QuotientGroup.mk' v.incl.range x) = v.outside x := by
  let s := QuotientGroup.lift v.incl.range v.outside (by
    rintro _ ⟨x,rfl⟩
    exact v.outside_incl x)
  refine ⟨s,?_,fun x => rfl⟩
  apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
  exact continuous_id.mul (inc.comp pr).inv

end
end ACSP.Kernel

