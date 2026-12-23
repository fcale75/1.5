import ACSP.DepthPeriods
import ACSP.DepthFixedCoset

/-! # Evaluation on the cosets of the period lattice -/
namespace ACSP.Sp.Parameter.Depth
open Matrix Weil
open scoped Matrix
noncomputable section
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {c s : Pˣ} {t : P}

structure Reps (I : Type) (O : Subring P) (c s : Pˣ) (Y : Type) [AddCommGroup Y] where
  pt : Y → I → P
  big : ∀ y, Large O s (pt y)
  cover : ∀ x : I → P, Large O s x → ∃ y, Small O c s (x-pt y)
  unique : ∀ y z, Small O c s (pt y-pt z) → y = z
  zero : Small O c s (pt 0)
  neg : ∀ y, Small O c s (-pt y-pt (-y))

variable [CharZero P] [ProperSpace P] {k : Type} [Field k] [CharP k 2]
    {ψ : P → kˣ} (A : Base O ψ) (i : I)
local notation "W" => Test k I P
local notation "ω" => A.action i c
variable {Y : Type} [AddCommGroup Y] (R : Reps I O c s Y)

theorem same_value (h : Bounds O c s t) {f : Test k I P}
    (fix : Fixed A i c t f) {x y : I → P} (b : Small O c s (x-y)) :
    f.val x = f.val y := by
  have e := periods A i h fix b x
  rw [sub_sub_cancel] at e
  exact e.symm

include R in
theorem determined (h : Bounds O c s t) {f z : Test k I P}
    (a : Fixed A i c t f) (b : Fixed A i c t z)
    (e : ∀ y, f.val (R.pt y) = z.val (R.pt y)) : f = z := by
  apply Subtype.ext
  funext x
  by_cases big : Large O s x
  · obtain ⟨y,hy⟩ := R.cover x big
    rw [same_value A i h a hy,same_value A i h b hy,e]
  exact (not_ne_iff.mp (mt (fixed_support A i h a x) big)).trans
    (not_ne_iff.mp (mt (fixed_support A i h b x) big)).symm

variable [Fintype Y]

theorem interpolate (h : Bounds O c s t) (u : Y → k) :
    ∃ f : W, Fixed A i c t f ∧ ∀ y, f.val (R.pt y) = u y := by
  classical
  obtain ⟨φ,hφ⟩ := exists_delta (I := I) A c s
  let T (y : Y) := Shift A c 0 (R.pt y) φ
  refine ⟨∑ y, u y • T y,?_,?_⟩
  · intro g hg
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [map_smul]
    exact congrArg (u y • ·) (fixed_coset A i h hg hφ (R.big y))
  intro y
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,T,translation]
  rw [Finset.sum_eq_single y]
  · rw [sub_self,hφ.1 _ small_zero,mul_one]
  · intro z _ ne
    rw [hφ.2 _ (fun b => ne (R.unique y z b).symm),mul_zero]
  simp

end
end ACSP.Sp.Parameter.Depth
