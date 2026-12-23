import ACSP.DepthNormalizer
import ACSP.OddWeil
import ACSP.ShearFixed

/-! # Passage to the global congruence kernel modulo its invariant characters -/
namespace ACSP.Sp.Parameter.Depth
open Kernel Levels Arithmetic
noncomputable section
variable {S G k : Type} [Group S] [Group G] [Field k] [TopologicalSpace G]
    [IsTopologicalGroup G]
    {δ : S →* G} {U : OpenSubgroup G} {W : Subgroup G}
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {t : P}
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous Sp.symplectic_topology
namespace Tower
variable (D : Tower δ U I O)
local notation "Π" => Arithmetic.p δ U
local notation "E₀" => GroupOf δ U
open OddTower
variable [T2Space G]

include D in
theorem whole_onto : Function.Surjective (Π) := (properties δ U D.compact D.dense).1

abbrev outside := D.atSubgroup ⊥

def outsideEquiv (k : Type) [Field k] :
    D.space k ≃ₗ[k] V (D.outside.comap (Π)) k := Arithmetic.pull k (D.identify ⊥).symm

theorem compatible (k : Type) [Field k] :
    Compatible D.place.incl (D.representation k) (D.outsideEquiv k).toLinearMap := by
  have comm : ∀ h ∈ D.place.incl.range, ∀ u ∈ D.outside, Commute h u := by
    rintro _ ⟨a,rfl⟩ u hu
    exact D.place.apart a u hu.2
  refine ⟨comm,fun a g e y x => ?_⟩
  let b : D.ambient := ⟨g,Subgroup.mem_comap.mpr (e.symm ▸ D.whole a)⟩
  have hb : D.localMap b = a := (congrArg D.place.proj e).trans (D.place.left a)
  have eq : D.representation k a = onV D.ambient D.localMap.ker k b :=
    (congrArg (D.representation k) hb.symm).trans (adelicV_apply k D.onto (ker_inner D.localMap) b)
  rw [eq]
  let l : D.outside.comap (Π) ≃ₜ* D.localMap.ker := (D.identify ⊥).symm
  change y.val (b⁻¹ • l x) = y.val (l (move (Π) comm g ⟨a,e.symm⟩ x))
  apply congrArg y.val
  apply Subtype.ext
  apply Subtype.ext
  change g⁻¹ * x.val * (g⁻¹)⁻¹ = g⁻¹ * x.val * g
  rw [inv_inv]

def toGlobal (k : Type) [Field k] : D.space k →ₗ[k] X (E₀) (Π).ker k :=
  (OddTower.project (Π) D.outside).comp (D.outsideEquiv k).toLinearMap

def globalAction (k : Type) [Field k] :=
  (adelic k D.whole_onto (ker_inner (Π))).comp D.place.incl

theorem global_equivariant (g : GroupSp I P) (x : D.space k) :
    D.toGlobal k (D.representation k g x) = D.globalAction k g (D.toGlobal k x) :=
  (D.compatible k).acts D.whole_onto g x

theorem global_kernel [CharZero P] (x : D.space k) (zero : D.toGlobal k x = 0)
    (g : GroupSp I P) : D.representation k g x = x := by
  have : Group.IsPerfect (GroupSp I P) := Sp.perfect
  have : Group.IsPerfect D.place.incl.range := Group.IsPerfect.ofSurjective
    (f := D.place.incl.rangeRestrict) D.place.incl.rangeRestrict_surjective
  obtain ⟨a,e⟩ := D.whole_onto (D.place.incl g)
  apply (D.outsideEquiv k).injective
  apply Subtype.ext
  funext y
  exact ((D.compatible k).equiv g a e x y).trans
    (OddTower.fixed D.whole_onto (D.compatible k).commute
      (D.outsideEquiv k x) zero a ⟨g,e.symm⟩ y)

end Tower
end
end ACSP.Sp.Parameter.Depth
