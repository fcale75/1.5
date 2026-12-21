import ACSP.OrthogonalBlock
import ACSP.SplitNorm
import ACSP.DefiniteNorm

/-!
# The first coordinate in arbitrary dimension

The point reflection fixes the negative coordinate and negates every
other coordinate. At a split place these signs occur on symplectic pairs.
-/
namespace ACSP.Hermitian.QuaternionModel
open Sp Matrix Module SplitUnitary Topology
open scoped Matrix Matrix.Norms.Operator
noncomputable section
variable {F D P I : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) [Fintype I] [DecidableEq I] (d : I → Fˣ) (i : I)

theorem norm_axis_ne :
    (B.hermitian d).h (Pi.basisFun D I i) (Pi.basisFun D I i) ≠ 0 := by
  rw [pair_axis]
  simp [Pi.basisFun_apply]

def pointAt [CharZero D] := Form.point (B.norm_axis_ne d i)

omit [DecidableEq I] in
theorem norm_perp (positive : ∀ j, j ≠ i → d j = 1)
    (hd : B.definite) (norm : B.NormTheorem) (x : I → D)
    (hx : x i = 0) (nz : (B.hermitian d).h x x ≠ 0) :
    Represented ((B.hermitian d).h x x) := by
  let a := ∑ j, B.nrd (x j)
  have eq : algebraMap F D a = (B.hermitian d).h x x := by
    unfold a
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [nrd_scalar]
    by_cases h : j = i
    · rw [h,hx]; simp
    simp [positive j h]
  have na : a ≠ 0 := by
    intro e
    rw [← eq,e,map_zero] at nz
    exact nz rfl
  have pos (σ : F →+* ℝ) : 0 < σ a⁻¹ := by
    rw [map_inv₀]
    apply inv_pos.mpr
    apply lt_of_le_of_ne _ ((map_ne_zero σ).mpr na).symm
    unfold a
    rw [map_sum]
    exact Finset.sum_nonneg fun j _ => B.nrd_nonneg hd (x j) σ
  obtain ⟨u,hu⟩ := norm a⁻¹ (inv_ne_zero na) pos
  refine ⟨u,?_⟩
  rw [← eq,← Algebra.commutes a u,mul_assoc,← B.nrd_scalar,hu,← map_mul,
    mul_inv_cancel₀ na,map_one]

namespace Place
variable {B} [Field P] [NeZero (2:P)] (v : Place B P)

abbrev rowsAt := (B.localModel v.σ).standardRows (localDiagonal d v.σ) v.δ v.adj

def splitMap : (B.hermitian d).group →* GroupSp I P :=
  (v.rowsAt d).equiv.symm.toMonoidHom.comp (B.localGroup d v.σ)

def signs (P : Type) [Field P] (i : I) : I → Pˣ := fun j => if j = i then 1 else -1

theorem map_point [CharZero D] :
    v.splitMap d (B.pointAt d i) = levi (gramMatrix (signs P i)) := by
  apply (v.rowsAt d).equiv.injective
  change (v.rowsAt d).equiv ((v.rowsAt d).equiv.symm _) = _
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply (Pi.basisFun (B.Local v.σ) I).ext
  intro j
  let b := Pi.basisFun (B.Local v.σ) I
  change (B.localGroup d v.σ (B.pointAt d i)).val (b j) = _
  rw [show b j = _ from (basis_map (B.toLocal v.σ) j).symm,localGroup,extendGroup_point,
    pointAt,Form.point_apply]
  by_cases e : j = i
  · subst j
    rw [Form.flip_self (B.norm_axis_ne d i),basis_map]
    exact ((B.localModel v.σ).torus_fixes (localDiagonal d v.σ) v.δ v.adj (signs P i)
      (i := i) (by simp [signs])).symm
  rw [Form.flip_perp (by rw [pair_axis]; simp [Pi.basisFun_apply,Ne.symm e])]
  have neg : B.toLocal v.σ ∘ (-Pi.basisFun D I j) = -b j := by
    rw [show b j = _ from (basis_map (B.toLocal v.σ) j).symm]
    funext k
    simp
  rw [neg,basis_map]
  exact ((B.localModel v.σ).torus_negates (localDiagonal d v.σ) v.δ v.adj (signs P i)
    (i := j) (by simp [signs,e])).symm

theorem point_signs [CharZero D] {j : I} (ne : j ≠ i) :
    ∃ x y : Vec I P, x ≠ 0 ∧ y ≠ 0 ∧
      act (v.splitMap d (B.pointAt d i)) x = x ∧ act (v.splitMap d (B.pointAt d i)) y = -y := by
  rw [map_point]
  let u (k : I) : Vec I P := Pi.single (.inl k) 1
  have nz (k : I) : u k ≠ 0 := by
    intro h
    simpa [u] using congrFun h (.inl k)
  refine ⟨u i,u j,nz i,nz j,?_,?_⟩ <;> funext k <;> cases k with
  | inl k =>
    by_cases h : k = i <;> by_cases e : k = j <;>
      simp_all [u,torus_left,signs]
  | inr k => simp [u,torus_right]

end Place
end
end ACSP.Hermitian.QuaternionModel
