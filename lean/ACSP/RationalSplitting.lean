import ACSP.DoubleExtension
import ACSP.ArithmeticFunctor

/-!
# Splitting a metaplectic class on the arithmetic completion

Twice the rational splitting differs from u by a character, necessarily
zero. The rational lift thus lands in the double extension. Over the
compact level it takes values in a profinite group.
-/
namespace ACSP.Kernel
noncomputable section
variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] {ρ : R →* G}
    {b : splitCocycles ρ} (D : Twice b) [Group.IsPerfect R]

theorem Twice.rational_lift : ∃ d : R →* DoubleExtension D, ∀ x, (d x).base = ρ x := by
  obtain ⟨t,ht⟩ := b.property.2.2.2.2
  have t1 : t 1 = 0 := by simpa [b.property.2.1] using ht 1 1
  let h : R →* Multiplicative Circle :=
    { toFun x := Multiplicative.ofAdd (t x + t x - D.u (ρ x))
      map_one' := by
        rw [t1,map_one,D.one,zero_add,sub_zero]
        rfl
      map_mul' x y := by
        apply Multiplicative.toAdd.injective
        change t (x*y) + t (x*y) - D.u (ρ (x*y)) =
          (t x + t x - D.u (ρ x)) + (t y + t y - D.u (ρ y))
        rw [map_mul,← sub_sub_cancel (t x + t y) (t (x*y)),ht,
          ← sub_sub_cancel (D.u (ρ x) + D.u (ρ y)) (D.u (ρ x * ρ y)),← D.eq]
        abel }
  have eq (x : R) : t x + t x = D.u (ρ x) := by
    have e : h x = 1 := Abelianization.commutator_subset_ker h Group.IsPerfect.mem_commutator
    exact sub_eq_zero.mp (congrArg Multiplicative.toAdd e)
  let d : R →* DoubleExtension D :=
    { toFun x := ⟨ρ x,t x,eq x⟩
      map_one' := DoubleExtension.ext (map_one ρ) t1
      map_mul' x y := DoubleExtension.ext (map_mul ρ x y)
        (by change t (x*y) = t x + t y - b.val (ρ x,ρ y)
            rw [← ht,sub_sub_cancel]) }
  exact ⟨d,fun _ => rfl⟩

end
end ACSP.Kernel

namespace ACSP.Arithmetic
open Kernel Topology
noncomputable section
variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G] [Group.IsPerfect R]
    (ρ : R →* G) (U : OpenSubgroup G) (cp : IsCompact (U : Set G))

include cp in
theorem arithmetic_splitting (size : Nat.card (Meta ρ) = 2) (b : splitCocycles ρ) :
    ∃ f : GroupOf ρ U → Circle, Continuous f ∧ ∀ x y,
      f x + f y - f (x*y) = b.val (p ρ U x,p ρ U y) := by
  obtain ⟨u,c,h⟩ := twice_boundary ρ size b
  let D : Twice b := ⟨u,c,h⟩
  obtain ⟨d,e⟩ := D.rational_lift
  let P := U.toSubgroup.comap (DoubleExtension.proj (D := D))
  have k : IsCompact (P : Set (DoubleExtension D)) := DoubleExtension.compact_over cp
  have sub (x : lattice ρ U) : d x.val ∈ P := by
    change (d x.val).base ∈ U
    rw [e]
    exact x.property
  obtain ⟨F,cF,hF⟩ := extend_lattice ρ U cp d P k sub
  have eq (x : GroupOf ρ U) : (F x).base = p ρ U x := by
    refine congrFun ((rational_dense ρ (cosetAction ρ U)).equalizer
      (DoubleExtension.base_ct.comp cF) (projection_continuous _ _) ?_) x
    funext r
    change (F (j ρ U r)).base = ρ r
    rw [hF,e]
  refine ⟨DoubleExtension.coord ∘ F,DoubleExtension.coord_ct.comp cF,fun x y => ?_⟩
  simp only [Function.comp_apply,map_mul,DoubleExtension.coord_mul,eq,sub_sub_cancel]

end
end ACSP.Arithmetic
