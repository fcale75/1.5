import ACSP.DihedralPicardSimilitude

/-! # Pullbacks of the origin and of a point of order two on the elliptic curve -/
namespace ACSP.Hermitian.Form.UnitPair.Frame
open Matrix Inversion
noncomputable section
variable {D O C I : Type} [DivisionRing D] [StarRing D] [Ring O] [StarRing O]
    [AddCommGroup C] [Fintype I] [DecidableEq I] {ι : OrderEmbedding O D}
variable {m : ℕ}
local notation "J" => Fin 3 ⊕ Fin m

structure EllipticRows (B : PicardAction ι I C) where
  origin : (I → O) → C
  translate : (I → O) → C
  even_origin : ∀ v, B.inv (origin v) = origin v
  even_translate : ∀ v, B.inv (translate v) = translate v
  degree_one : ∀ v i j, B.polar (origin v) i j = star (ι.inc (v i)) * ι.inc (v j)
  same_degree : ∀ v, B.polar (translate v) = B.polar (origin v)

namespace EllipticRows
variable {B : PicardAction ι (Fin 3 ⊕ Fin m) C} (R : EllipticRows B)
local notation "x₀" => (Sum.inl (0 : Fin 3) : Fin 3 ⊕ Fin m)
local notation "y₀" => (Sum.inl (1 : Fin 3) : Fin 3 ⊕ Fin m)
local notation "z₀" => (Sum.inl (2 : Fin 3) : Fin 3 ⊕ Fin m)

def poincare := R.origin (Pi.single x₀ 1 + Pi.single z₀ 1) -
  R.origin (Pi.single x₀ 1) - R.origin (Pi.single z₀ 1)

def bundle := R.poincare + R.origin (Pi.single y₀ 1) +
  ∑ i : Fin m, R.translate (Pi.single (Sum.inr i) 1)

theorem symmetric : B.inv R.bundle = R.bundle := by
  simp only [bundle,poincare,map_add,map_sub,map_sum,R.even_origin,R.even_translate]

theorem polar_axis (i : J) : B.polar (R.origin (Pi.single i 1)) = Matrix.single i i 1 := by
  ext a b
  rw [R.degree_one,Matrix.single_apply,Pi.single_apply,Pi.single_apply]
  by_cases u : a = i <;> by_cases v : b = i <;> simp [u,v] <;> grind

theorem polar_poincare :
    B.polar R.poincare = Matrix.single x₀ z₀ 1 + Matrix.single z₀ x₀ 1 := by
  rw [poincare,map_sub,map_sub,R.polar_axis,R.polar_axis]
  ext a b
  simp only [Matrix.sub_apply,Matrix.add_apply,R.degree_one,Pi.add_apply,map_add,star_add,
    add_mul,mul_add]
  have row (i j : J) : star (ι.inc ((Pi.single i 1 : (J) → O) a)) *
      ι.inc ((Pi.single j 1 : (J) → O) b) = Matrix.single i j 1 a b := by
    rw [Matrix.single_apply,Pi.single_apply,Pi.single_apply]
    by_cases u : a = i <;> by_cases v : b = j <;> simp [u,v,eq_comm]
  rw [row,row,row,row]
  abel

end EllipticRows
end
end ACSP.Hermitian.Form.UnitPair.Frame
