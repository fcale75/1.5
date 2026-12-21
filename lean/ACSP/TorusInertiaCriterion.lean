import ACSP.RegularToralParameter
import ACSP.SplitTorusRecovery
import ACSP.InertialDiagonal

/-! # Ramification of a toral parameter is detected on integral units -/
namespace ACSP.Picard.Sim
open LocalInertia CategoryTheory
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]

open scoped Classical
local notation "T" => Torus ℚ_[t] I
local notation "W" => weil t

def integralTorus (x : T) : Prop :=
  x.1.val.valuation = 0 ∧ ∀ i j, (x.2 i j).val.valuation = 0

theorem toral_inertia_iff [Fintype I] (η : (T) →* kˣ) :
    (∃ g : inertia ℚ_[t], toralImage η ⟨(g.val,1),at_zero g.property⟩ ≠ 1) ↔
      ∃ x, integralTorus x ∧ η x ≠ 1 := by
  constructor
  · rintro ⟨g,hg⟩
    let w : weil t := ⟨(g.val,1),at_zero g.property⟩
    let u := artin t w
    have v : u.val.valuation = 0 := (artin_degree_zero_iff u).mp ⟨w,rfl,rfl⟩
    by_contra! trivial
    apply hg
    have h : torusParameter η w = 1 := by
      apply Prod.ext
      · exact trivial (multiplierUnit u) ⟨v,fun _ _ => Padic.valuation_one⟩
      · funext i j
        refine trivial (diagonalUnit i j u) ⟨Padic.valuation_one,?_⟩
        intro a b
        change ((if a = i ∧ b = j then u else 1 : ℚ_[t]ˣ).val).valuation = 0
        split
        · exact v
        · exact Padic.valuation_one
    exact (congrArg diag h).trans (map_one _)
  · rintro ⟨x,hx,ne⟩
    by_contra! unram
    have eq (u : ℚ_[t]ˣ) (v : u.val.valuation = 0) :
        η (multiplierUnit u) = 1 ∧ ∀ i j, η (diagonalUnit i j u) = 1 := by
      obtain ⟨w,hw,rfl⟩ := (artin_degree_zero_iff u).mpr v
      have hi : w.val.1 ∈ inertia ℚ_[t] := (degree_zero _).mp (by rw [← hw]; exact w.property)
      have same : (⟨(w.val.1,1),at_zero hi⟩ : weil t) = w := Subtype.ext (Prod.ext rfl hw.symm)
      have e := unram ⟨_,hi⟩
      change toralImage η ⟨(w.val.1,1),at_zero hi⟩ = 1 at e
      rw [same] at e
      have a : torusParameter η w = 1 := diagonal_injective (e.trans (map_one diag).symm)
      exact ⟨congrArg Prod.fst a,fun i j => congrFun (congrFun (congrArg Prod.snd a) i) j⟩
    apply ne
    have d (i j) := (eq _ (hx.2 i j)).2 i j
    rw [← torus_decomposition x,map_mul,(eq _ hx.1).1]
    simp only [map_prod,d,Finset.prod_const_one,one_mul]


end
end ACSP.Picard.Sim
