import ACSP.HeckeNormal
import ACSP.PureFactor
import ACSP.GoodHeckePlaces

/-! # The two identities needed for semisimplicity on quaternion classes -/
namespace ACSP.ClassSet
open Hermitian Matrix
noncomputable section

theorem squareFactors_range {F D A : Type} [Field F] [CharZero F]
    [DivisionRing D] [StarRing D] [Algebra F D] [Group A] (B : QuaternionModel F D)
    (δ : Dˣ →* A) : SquareFactors δ.range := by
  have pure (u : Dˣ) (hu : star (u : D) = -(u : D)) (k : δ.range) :
      Commute (δ.rangeRestrict u * δ.rangeRestrict u) k := by
    obtain ⟨c, hc⟩ := B.fixed (x := (u : D) * u) (by rw [star_mul,hu,neg_mul_neg])
    obtain ⟨v,rfl⟩ := δ.rangeRestrict_surjective k
    have e : u*u*v = v*(u*u) := by
      apply Units.ext
      simp only [Units.val_mul,← hc]
      exact Algebra.commutes _ _
    show δ.rangeRestrict u * δ.rangeRestrict u * δ.rangeRestrict v =
      δ.rangeRestrict v * (δ.rangeRestrict u * δ.rangeRestrict u)
    rw [← map_mul, ← map_mul, ← map_mul, e]
  intro g
  obtain ⟨v,rfl⟩ := δ.rangeRestrict_surjective g
  obtain ⟨p,hp,s,t⟩ := Isotropic.pureFactor B (v : D)
  let u := Units.mk0 p hp
  refine ⟨δ.rangeRestrict u,pure u s,?_⟩
  rw [← map_mul]
  exact pure (u*v) t

variable {K : Type} [Field K]

def interchange (K : Type) [Field K] : GL (Fin 2) K :=
  ⟨!![0,1;1,0],!![0,1;1,0],by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two,one_apply],by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two,one_apply]⟩

theorem integral_interchange (O : Subring K) : integralGL O (interchange K) := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    first | exact O.one_mem | exact O.zero_mem

theorem inverse_dilation (u : Kˣ) :
    GeneralLinearGroup.scalar (Fin 2) u⁻¹ * SplitCoordinates.dilation u =
      interchange K * (SplitCoordinates.dilation u)⁻¹ * interchange K := by
  apply Units.ext
  simp only [Units.val_mul, GeneralLinearGroup.coe_scalar]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [interchange, SplitCoordinates.dilation, Sp.Line.scale, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.scalar_apply, Matrix.diagonal_apply]

theorem central_scalar (u : Kˣ) (x : GL (Fin 2) K) :
    Commute (GeneralLinearGroup.scalar (Fin 2) u) x := by
  apply Units.ext
  simp only [Units.val_mul,GeneralLinearGroup.coe_scalar]
  exact (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).eq

theorem central_factor {L H : Type} [Group L] [Group H] (v : Detection.Factor L H)
    (z : L) (hz : ∀ x, Commute z x) (g : H) : Commute (v.incl z) g := by
  let k := (v.incl (v.proj g))⁻¹ * g
  have hk : v.proj k = 1 := by unfold k; rw [map_mul, map_inv, v.left, inv_mul_cancel]
  have e : v.incl (v.proj g) * k = g := mul_inv_cancel_left _ _
  have c := ((hz (v.proj g)).map v.incl).mul_right (v.apart z k hk)
  rwa [e] at c

end
end ACSP.ClassSet
