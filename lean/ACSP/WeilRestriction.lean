import ACSP.ThreeVariables
import ACSP.OddPlane

/-!
# Restricting the three-variable Weil representation to the last pair

Only the shear and change-of-variable formulas are used here.
The shears in the other two variables distinguish z up to sign.
Dilation then compares those two slices with the slice at zero.
-/
namespace ACSP.Sp.ThreeVariables
open Matrix Shear Slices Weil Axis Projection OddDivision
open scoped Matrix
noncomputable section
variable {P k : Type*} [Field P] [Field k] [TopologicalSpace P] [IsTopologicalRing P]
    [NeZero (2:P)] {ψ : P → kˣ} {c : P} (M : ThreeVariables ψ c)
    (D : CharacterData ψ) (nc : c ≠ 0)
    {a : SpecialLinearGroup (Fin 2) P →* GroupSp (Fin 3) P} (ha : ActsOnPair 2 a)

omit [IsTopologicalRing P] in
include D nc in
theorem transverse (t : P) (z : P × P) (u : P) (w : P × P) (ne : z ≠ w) (nn : z ≠ -w) :
    ∃ (i j : Fin 2) (r : P),
      ψ (trace (point c (column P (t,z)) * Shear.row i.castSucc j.castSucc r)) ≠
      ψ (trace (point c (column P (u,w)) * Shear.row i.castSucc j.castSucc r)) := by
  by_contra! eq
  have sym (x : Col P) : (point c x).IsSymm := by
    ext i j
    simp only [point,transpose_apply,of_apply]
    ring
  let v : P → P × P → Fin 2 → P := fun s x i => column P (s,x) i.castSucc
  have same (i j) : v t z i * v t z j = v u w i * v u w j := by
    apply mul_left_cancel₀ nc
    rw [← mul_assoc,← mul_assoc]
    apply mul_left_cancel₀ (NeZero.ne (2:P))
    apply pair_separates D.add D.nt
    intro r
    have h := eq i j r
    rw [row_trace (sym _),row_trace (sym _)] at h
    exact h
  rcases Projection.same_sign same with h|h
  · exact ne (Prod.ext (congrFun h 0) (congrFun h 1))
  exact nn (Prod.ext (congrFun h 0) (congrFun h 1))

include D nc ha in
theorem on_line : OnLine (M.ω.comp a) := by
  refine ⟨?_,M.even ha⟩
  intro g t z u w ne nn
  obtain ⟨i,j,r,h⟩ := transverse D nc t z u w ne nn
  let B := Shear.row i.castSucc j.castSucc r
  let b := upper B (row_symmetric _ _ _)
  have ct : Continuous (fun x => trace (point c (column P x) * B)) := by
    have ec : Continuous (column P) := (columnHomeo P).continuous
    unfold point
    fun_prop (disch := assumption)
  refine ⟨_,(M.ω b).toLinearMap,(D.lc.comp_continuous ct).comp Units.val,
    fun e => h (Units.ext e),fun f x => M.shear B _ f x,fun f => ?_⟩
  change M.ω (a g) (M.ω b f) = M.ω b (M.ω (a g) f)
  rw [← LinearEquiv.mul_apply,← LinearEquiv.mul_apply]
  exact congrArg (fun l : Three k P ≃ₗ[k] Three k P => l f) ((ha.shear g i j r).map M.ω).eq

variable [LocallyCompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]

def unary (D : CharacterData ψ) (nc : c ≠ 0) (ha : ActsOnPair 2 a) :
    SpecialLinearGroup (Fin 2) P →* EvenSpace k P ≃ₗ[k] EvenSpace k P :=
  (M.on_line D nc ha).action (exists_test_one k (P × P)).choose_spec

include D nc ha in
theorem same_slices (g : SpecialLinearGroup (Fin 2) P) (f : Three k P) (z : P × P)
    (y : EvenSpace k P) (eq : ∀ t, f.val (t,z) = y.val t)
    (neg : ∀ t, f.val (t,-z) = y.val t) (t : P) :
    (M.ω (a g) f).val (t,z) = (M.unary D nc ha g y).val t :=
  (M.on_line D nc ha).slice (exists_test_one k (P × P)).choose_spec
    (M.scales ha) D.nz D.lim g f z y eq neg t

def planeModels {C : Type*} {params : C → P} (D : CharacterData ψ)
    (nz : ∀ j, params j ≠ 0) (ha : ActsOnPair 2 a) (L : ∀ j, ThreeVariables ψ (params j)) :
    PlaneModels ψ params a (Three k P) (P × P) where
  e := column P
  ec := (columnHomeo P).continuous
  ei := (columnHomeo P).symm.continuous
  ω j := (L j).ω
  M j := (L j).scalar
  cp j := (L j).compact
  Ω j := (L j).unary D (nz j) ha
  plane j := (L j).same_slices D (nz j) ha

end
end ACSP.Sp.ThreeVariables
