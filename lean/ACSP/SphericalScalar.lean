import ACSP.SphericalGoodPrime
import ACSP.MaximalIntegralGL

/-! # A determinant preserving group chart respects scalar matrices

Use the matrix with off-diagonal entries u and 1. Its square is scalar
and it does not commute with the upper shear. Its image must therefore
have trace zero, so its square is minus its reduced norm.
-/
namespace ACSP.ClassSet.Neighbor
open Matrix SplitCoordinates
noncomputable section
variable {P D : Type} [Field P] [Ring D] [StarRing D] [Algebra P D]

theorem square_central {x y : D} (nc : x*y ≠ y*x)
    (sq : Commute (x*x) y) {a : P} (norm : x * star x = algebraMap P D a)
    (tr : ∃ t : P, x + star x = algebraMap P D t) :
    x*x = algebraMap P D (-a) := by
  obtain ⟨t,ht⟩ := tr
  have eq : x*x + algebraMap P D a = t • x := by
    rw [← norm,← mul_add,ht,Algebra.smul_def,Algebra.commutes t x]
  have c := (sq.add_left (Algebra.commutes a y)).eq
  rw [eq,smul_mul_assoc,mul_smul_comm] at c
  have z : t = 0 := by
    by_contra ne
    exact nc (smul_right_injective D ne c)
  rw [z,zero_smul] at eq
  rw [map_neg]
  exact eq_neg_of_add_eq_zero_left eq

theorem chart_scalar (e : GL (Fin 2) P ≃* Dˣ)
    (norm : ∀ g, (e g).val * star (e g).val = algebraMap P D g.val.det)
    (tr : ∀ x : D, ∃ t : P, x + star x = algebraMap P D t) (u : Pˣ) :
    (e (GeneralLinearGroup.scalar (Fin 2) u)).val = algebraMap P D u.val := by
  let g := dilation u * interchange P
  have mat : g.val = !![0,u.val;1,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g,dilation,Sp.Line.scale,interchange,Matrix.mul_apply,Fin.sum_univ_two]
  have sq : g*g = GeneralLinearGroup.scalar (Fin 2) u := by
    apply Units.ext
    rw [Units.val_mul,mat,GeneralLinearGroup.coe_scalar]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  have nc : g * upperOne P ≠ upperOne P * g := by
    intro h
    have c := congrArg (fun m : GL (Fin 2) P => m.val 0 0) h
    simp [Units.val_mul,mat,upperOne,Matrix.mul_apply,Fin.sum_univ_two] at c
  have neq : (e g).val * (e (upperOne P)).val ≠ (e (upperOne P)).val * (e g).val := by
    intro h
    apply nc
    apply e.injective
    rw [map_mul e g (upperOne P),map_mul e (upperOne P) g]
    exact Units.ext h
  have comm : Commute ((e g).val * (e g).val) (e (upperOne P)).val := by
    rw [← Units.val_mul,← map_mul,sq]
    exact congrArg Units.val ((central_scalar u (upperOne P)).map e).eq
  have h := square_central neq comm (norm g) (tr _)
  rw [← Units.val_mul,← map_mul,sq,mat,det_fin_two] at h
  simpa using h

end
end ACSP.ClassSet.Neighbor
