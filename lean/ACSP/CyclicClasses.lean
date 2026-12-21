import ACSP.CyclicPair
import ACSP.TateReduction

/-! # The two coordinates of the discriminant group

The representatives are (x/p,y) modulo the lattice with generators
(1,0),(0,p). Reduction of (x,y) gives the two coordinates.
-/
namespace ACSP.Arithmetic.Dihedral.Cyclic
open RankOne Tate Sp
open scoped Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def representative (x : Vec Unit ℤ_[p]) : Fin 2 → ℚ_[p] :=
  ![(x (.inl ()) : ℚ_[p]) / p,(x (.inr ()) : ℚ_[p])]

theorem same_class (x y : Vec Unit ℤ_[p]) :
    representative x - representative y ∈ vectors (newDiag p) ↔ red x = red y := by
  rw [newDiag,diag_vectors]
  have nz := Picard.padic_nz p
  constructor
  · rintro ⟨s,t,⟨w,rfl⟩,e⟩
    have e₁ : (s : ℚ_[p]) = (x (.inl ()) : ℚ_[p]) / p - (y (.inl ()) : ℚ_[p]) / p :=
      congrFun e 0
    rw [← sub_div,eq_div_iff nz,mul_comm] at e₁
    have l : x (.inl ()) - y (.inl ()) = (p : ℤ_[p]) * s := by
      apply PadicInt.ext
      rw [PadicInt.coe_sub,PadicInt.coe_mul,PadicInt.coe_natCast,e₁]
    have r : x (.inr ()) - y (.inr ()) = (p : ℤ_[p]) * w := by
      apply PadicInt.ext
      rw [PadicInt.coe_sub]
      exact (congrFun e 1).symm
    ext (j|j) <;> cases j <;>
      simp only [red,← sub_eq_zero,← map_sub,l,r,map_mul,map_natCast,ZMod.natCast_self,zero_mul]
  · intro h
    obtain ⟨z,hz⟩ := same_red h
    refine ⟨z (.inl ()),(p : ℤ_[p]) * z (.inr ()),dvd_mul_right _ _,?_⟩
    have e (j) : (x j : ℚ_[p]) - (y j : ℚ_[p]) = (p : ℚ_[p]) * (z j : ℚ_[p]) := by
      rw [← PadicInt.coe_sub,← PadicInt.coe_natCast,← PadicInt.coe_mul]
      exact congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) (congrFun hz j)
    ext j
    fin_cases j <;> simp [pair,representative,← sub_div,e,mul_div_cancel_left₀ _ nz]

theorem diagonal_class (u : ℤ_[p]ˣ) (x : Vec Unit ℤ_[p]) :
    (Matrix.SpecialLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) (torus u)).val *ᵥ representative x =
      representative (Tate.scale () u x) := by
  have entries (j k) :
      (Matrix.SpecialLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) (torus u)).val j k =
      ((torus u).val j k : ℚ_[p]) := rfl
  ext j
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,entries]
  fin_cases j <;> simp [torus,representative,
    Tate.scale,insertPair,mul_div_assoc]

theorem axes_scale (u : ℤ_[p]ˣ) (x : Vec Unit ℤ_[p]) :
    (changePair p).B (Tate.scale () u x) = Tate.scale () u ((changePair p).B x) := by
  ext (j|j) <;> cases j <;> simp [changePair,axes,Tate.scale,insertPair,mul_left_comm]

variable {A X : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [TopologicalSpace X] [Zero X] (B : Block p A X)

def Block.OnClasses (γ : (B.level (newDiag p)).toSubgroup →*
    Vec Unit (ZMod p) ≃ₗ[ZMod p] Vec Unit (ZMod p)) : Prop :=
  ∀ q x, ∃ y, red y = γ q (red x) ∧
    (B.τ q.val (representative x,0)).1 - representative y ∈ vectors (newDiag p)

theorem Block.conjugates {γ : (B.level (newDiag p)).toSubgroup →*
    Vec Unit (ZMod p) ≃ₗ[ZMod p] Vec Unit (ZMod p)} (h : B.OnClasses γ) :
    (changePair p).Conjugates γ B.ι () := by
  intro q u e x y hy
  obtain ⟨z,hz,eq⟩ := h q x
  rw [e,B.pair_action,Prod.fst,diagonal_class,same_class] at eq
  have ey := (changePair p).injective (hy.trans (axes_scale u x).symm)
  rw [ey,eq,hz]

end
end ACSP.Arithmetic.Dihedral.Cyclic
