import ACSP.CurveCoordinateSections

/-! # Splitting off the highest pole in the polynomial space -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n : ℕ}
    {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module k (V n)]
set_option maxHeartbeats 400000

namespace CoordinateSections
variable [IsAlgClosed k] (D : CoordinateSections k V)

def widen (z : Space k n) : Space k (n+1) :=
  times z (one k 1)

omit [IsAlgClosed k] in
theorem read_widen (z : Space k n) {x y : k} (g : (E k).toAffine.Nonsingular x y) :
    read (widen z) x y = read z x y := by
  rw [widen,read_times _ _ g,read_one,mul_one]

omit [IsAlgClosed k] in
theorem widen_near (z : Space k n) : vanishes (widen z) 0 := by
  have h : poly (one k 1) = 1 := by simp [poly,one,make,normPoly]
  rw [Affine.Point.zero_def,vanishes,widen,poly_times,h,mul_one]
  exact Nat.lt_succ_of_le (degree_le z)

omit [IsAlgClosed k] in
theorem top_zero (z : Space k n) {w : Space k (n+1)}
    (hw : ¬ vanishes w 0) (a : k) :
    vanishes (widen z + a • w) 0 ↔ a = 0 := by
  constructor
  · intro h
    by_contra ne
    have s := vanishes_sub h (widen_near z)
    rw [add_sub_cancel_left,scale _ ne] at s
    exact hw s
  · rintro rfl
    rw [zero_smul,add_zero]
    exact widen_near z

theorem split_polynomial (pos : 0 < n) {w : Space k (n+1)}
    (hw : ¬ vanishes w 0) :
    ∃ f : (Space k n × k) ≃ₗ[k] Space k (n+1), ∀ z a, f (z,a) = widen z + a • w := by
  let u : Space k n →ₗ[k] Space k (n+1) :=
    { toFun := widen
      map_add' := by
        intro v t
        apply determined ∅
        intro x _ y g
        rw [read_add,read_widen _ g,read_widen _ g,read_widen _ g,read_add]
      map_smul' := by
        intro a v
        apply determined ∅
        intro x _ y g
        change read (widen (a • v)) x y = read (a • widen v) x y
        rw [read_scale,read_widen _ g,read_widen _ g,read_scale] }
  let f := u.coprod ((LinearMap.id : k →ₗ[k] k).smulRight w)
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    rintro ⟨z,a⟩ h
    change widen z + a • w = 0 at h
    have eq := (top_zero z hw a).mp (by rw [h]; exact zero_vanishes (Nat.succ_pos _) _)
    subst a
    rw [zero_smul,add_zero] at h
    have e : z = 0 := by
      apply determined ∅
      intro x _ y g
      rw [← read_widen _ g,h]
      simp [read]
    rw [e]
    rfl
  have := finite k n
  have := finite k (n+1)
  have d : Module.finrank k (Space k n × k) = Module.finrank k (Space k (n+1)) := by
    rw [Module.finrank_prod,Module.finrank_self,dimension _ _ pos,dimension _ _ (Nat.succ_pos n)]
  exact ⟨LinearEquiv.ofInjectiveOfFinrankEq f inj d,fun _ _ => rfl⟩

end CoordinateSections
end
end ACSP.Inversion.HamiltonCurve.Pole
