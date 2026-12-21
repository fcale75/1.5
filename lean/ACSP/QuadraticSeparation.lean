import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Algebra.Module.ZMod

/-! # Separating an element from an open subgroup containing the squares -/
namespace ACSP.FiniteIdeles

theorem quadratic_separation {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    (S : Subgroup A) (op : IsOpen (S : Set A)) (sq : ∀ y : A, y^2 ∈ S)
    {x : A} (hx : x ∉ S) :
    ∃ ε : A →* Multiplicative (ZMod 2), IsLocallyConstant ε ∧ S ≤ ε.ker ∧
      ε x = Multiplicative.ofAdd 1 := by
  let q := QuotientGroup.mk' S
  let V := Additive (A ⧸ S)
  let _ : Module (ZMod 2) V := AddCommGroup.zmodModule (by
    intro a
    obtain ⟨y,hy⟩ := QuotientGroup.mk'_surjective S a.toMul
    have eq : a = Additive.ofMul (q y) := congrArg Additive.ofMul hy.symm
    rw [eq,← ofMul_pow,← map_pow]
    exact congrArg Additive.ofMul ((QuotientGroup.eq_one_iff (y^2)).mpr (sq y)))
  have ne : Additive.ofMul (q x) ≠ 0 :=
    fun h => hx ((QuotientGroup.eq_one_iff x).mp (congrArg Additive.toMul h))
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) ne
  let g := AddMonoidHom.toMultiplicativeRight f.toAddMonoidHom
  let _ : DiscreteTopology (A ⧸ S) := QuotientGroup.discreteTopology op
  have cq : Continuous q := QuotientGroup.continuous_mk
  refine ⟨g.comp q,(IsLocallyConstant.of_discrete g).comp_continuous cq,?_,
    congrArg Multiplicative.ofAdd hf⟩
  intro y hy
  have h : q y = 1 := (QuotientGroup.eq_one_iff y).mpr hy
  rw [MonoidHom.mem_ker,MonoidHom.comp_apply,h,map_one]

end ACSP.FiniteIdeles
