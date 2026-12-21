import ACSP.TwistedOperator

/-!
# Interchanging the axes at a split auxiliary place

Remove the determinant-one factor of the quaternion matrix and
introduce the Weyl element. The new upper right entry of the level
matrix is minus the determinant times the old lower left entry.
-/
namespace ACSP.Balls.OddPlace
open Sp.Line Matrix
noncomputable section
variable {T k : Type} [Field k] [Group T] [TopologicalSpace T] {Δ : Subgroup T}
    (v : OddPlace T k Δ)

structure MatrixAt (θ : T ≃* T) where
  B : (Matrix (Fin 2) (Fin 2) v.P)ˣ
  p : SL v.P → SL v.P
  comm : ∀ g, θ (v.i g) = v.i (p g)
  conj : ∀ g, (p g).val * B.val = B.val * g.val
  integral : ∀ i j, B.val i j ∈ v.O
  a : v.Oˣ
  det : B.val.det = a.val.val

def exchange (a : v.Oˣ) (g : SL v.P) : SL v.P :=
  Sp.Line.twist (Units.map v.O.subtype.toMonoidHom a) (weyl v.P*g*(weyl v.P)⁻¹)

def switched (a : v.Oˣ) (X : Matrix (Fin 2) (Fin 2) v.O) :=
  !![X 1 1, -(a.val*X 1 0); -(a.inv*X 0 1), X 0 0]

theorem level_exchange (a : v.Oˣ) {m : ℕ} {X : Matrix (Fin 2) (Fin 2) v.O}
    {g : SL v.P} (lev : v.Level m X g) :
    v.Level m (v.switched a X) (v.exchange a g) := by
  unfold Level
  change (change (Units.map v.O.subtype.toMonoidHom a) (weyl v.P*g*(weyl v.P)⁻¹)).val = _
  have e : (weyl v.P*g*(weyl v.P)⁻¹).val =
      (weyl v.P).val * g.val * (weyl v.P).val.adjugate := rfl
  unfold Level at lev
  have inv : ((a⁻¹).val.val : v.P) = a.val.val⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    exact congrArg Subtype.val a.inv_val
  simp only [change,e,lev]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weyl,switched,Matrix.adjugate_fin_two,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,inv] <;>
    ring

variable {v} {θ : T ≃* T}

theorem MatrixAt.interchange (M : v.MatrixAt θ) :
    ∃ h : SL v.P, ∀ g, θ (v.i g)*v.i h = v.i h*v.i (v.exchange M.a g) := by
  let a := Units.map v.O.subtype.toMonoidHom M.a
  have hi : a.inv ∈ v.O := M.a.inv.property
  obtain ⟨h,_,e⟩ := factor_integral a hi M.B M.det M.integral M.conj
  let w := weyl v.P
  let r := Sp.Line.twist a
  refine ⟨h*r w⁻¹,fun g => ?_⟩
  rw [M.comm,← map_mul,← map_mul]
  apply congrArg v.i
  have eq : M.p g * h = h * r g := by
    have he : h⁻¹ * M.p g = r g * h⁻¹ := e g
    calc
      _ = h * (h⁻¹ * M.p g) * h := by group
      _ = _ := by rw [he]; group
  change M.p g * (h*r w⁻¹) = h*r w⁻¹*r (w*g*w⁻¹)
  rw [← mul_assoc,eq,map_mul r,map_mul r,map_inv r]
  group

end
end ACSP.Balls.OddPlace
