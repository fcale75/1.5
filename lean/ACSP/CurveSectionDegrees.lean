import ACSP.CurveCoordinateStep

/-! # Every positive degree from the coordinates of pole orders two and three -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n : ℕ}
    {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module k (V n)]
set_option maxHeartbeats 380000

namespace CoordinateSections
variable [IsAlgClosed k] (D : CoordinateSections k V)

theorem model_one : D.model 1 := by
  obtain ⟨y,h⟩ := all_x (0 : k)
  let P : Points k := .some 0 y h
  have nz : P ≠ 0 := Affine.Point.some_ne_zero h
  let f := (LinearMap.id : k →ₗ[k] k).smulRight D.unit
  have bij : Function.Bijective f := by
    refine ⟨?_,fun s => (D.span s).imp fun a eq => eq.symm⟩
    intro a b eq
    change a • D.unit = b • D.unit at eq
    have e := congrArg (D.val 1 P) eq
    rwa [map_smul,map_smul,D.unit_value _ nz,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at e
  let g := (LinearMap.id : k →ₗ[k] k).smulRight (one k 1)
  have inj : Function.Injective g := by
    intro a b eq
    exact smul_left_injective k (one_ne k 1) eq
  have := finite k 1
  let u := LinearEquiv.ofBijective f bij
  let v := LinearEquiv.ofInjectiveOfFinrankEq g inj
    (by rw [Module.finrank_self,dimension k 1 (by decide)])
  refine ⟨u.symm.trans v,?_,?_⟩
  · intro s x y h
    obtain ⟨a,rfl⟩ := u.surjective s
    rw [LinearEquiv.trans_apply,u.symm_apply_apply]
    change D.val 1 _ (a • D.unit) = read (a • one k 1) x y
    rw [map_smul,D.unit_value _ (Affine.Point.some_ne_zero h),smul_eq_mul,read_scale,read_one]
  · intro s
    obtain ⟨a,rfl⟩ := u.surjective s
    rw [LinearEquiv.trans_apply,u.symm_apply_apply]
    change vanishes (a • one k 1) 0 ↔ D.val 1 0 (a • D.unit) = 0
    rw [map_smul,D.unit_zero,smul_zero]
    refine iff_of_true ?_ rfl
    by_cases e : a = 0
    · rw [e,zero_smul]
      exact zero_vanishes (by decide) _
    rw [scale _ e,one_vanishes (by decide)]

theorem model_step (pos : 0 < n) (m : D.model n) : D.model (n+1) := by
  obtain ⟨t,z,r,nz,ht⟩ := D.next_pole pos m
  obtain ⟨f,hf⟩ := D.split_at_origin pos m ht
  obtain ⟨g,hg⟩ := split_polynomial pos nz
  obtain ⟨e,he,_⟩ := m
  let u := f.symm.trans ((e.prodCongr (LinearEquiv.refl k k)).trans g)
  have eq (s : V n) (a : k) : u (f (s,a)) = widen (e s) + a • z := by
    unfold u
    rw [LinearEquiv.trans_apply,f.symm_apply_apply]
    exact hg _ _
  refine ⟨u,?_,?_⟩
  · intro v x y h
    obtain ⟨⟨s,a⟩,rfl⟩ := f.surjective v
    rw [eq,hf,map_add,map_smul,smul_eq_mul,read_add,read_scale,r x y h,
      reads.pad D (he s) pos x y h]
  · intro v
    obtain ⟨⟨s,a⟩,rfl⟩ := f.surjective v
    have zero := (D.kernel n pos _).mpr ⟨s,rfl⟩
    rw [eq,hf,map_add,zero,zero_add,map_smul,smul_eq_mul,top_zero _ nz,
      mul_eq_zero,or_iff_left ht]

theorem all_degrees (pos : 0 < n) : D.model n := by
  change 1 ≤ n at pos
  induction n, pos using Nat.le_induction with
  | base => exact D.model_one
  | succ n h ih => exact D.model_step h ih

end CoordinateSections
end
end ACSP.Inversion.HamiltonCurve.Pole
