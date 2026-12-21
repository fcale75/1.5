import ACSP.CechEulerRank

/-! # Descent of the degree formula by an isogeny

For a finite étale quotient f, the Euler characteristic scales by its
degree. Pullback of the polarization composes with f and its dual, so
its degree scales by the square of the degree of f.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory LocalFrameMap Index Matrix
noncomputable section
variable {k : Type} [Field k] {T Z Y : Over (Spec (CommRingCat.of k))}
    {I Pic R : Type} [Fintype I] [DecidableEq I] [AddCommGroup Pic]
    [Ring R] {incl : Matrix I I ℤ →+* R}
    {D : PowerRR incl Pic} {U : Pic → T.left.Modules}
    (M : MumfordCover T Z D U)

theorem MumfordCover.degree_square (f : T ⟶ Z)
    (cover : IsFinite f.left ∧ Etale f.left ∧ Surjective f.left)
    (positive : 0 < M.degree f) (L : Z.left.Modules) (line : locallyFreeOne L) (d : Pic)
    (up : Nonempty ((Scheme.Modules.pullback f.left).obj L ≅ U d))
    (q : ℕ) (scale : D.δ (D.polar d) = M.degree f * q * M.degree f) :
    (M.euler L)^2 = (q : ℤ) := by
  have eq : D.χ d = (M.degree f : ℤ) * M.euler L :=
    M.scale f cover.1 cover.2.1 cover.2.2 L line d up
  have h := D.rr d
  rw [eq,mul_pow,scale,Nat.cast_mul,Nat.cast_mul,mul_right_comm (M.degree f : ℤ) (q : ℤ),
    ← sq] at h
  exact mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr positive.ne')) h

variable [GrpObj Y] [GrpObj Z]

/-- A degree function with the usual interpretation on isogenies. -/
def degreeByKernel (deg : (Z ⟶ Y) → ℕ) : Prop :=
  ∀ g, IsMonHom g → deg g ≠ 0 → kernelLength g (deg g : ℤ)

theorem degreeByKernel.of_square {deg : (Z ⟶ Y) → ℕ} (h : degreeByKernel deg)
    (g : Z ⟶ Y) (hom : IsMonHom g) {d : ℤ} (nz : d ≠ 0) (eq : d^2 = (deg g : ℤ)) :
    kernelLength g (d^2) := by
  rw [eq]
  apply h g hom
  intro zero
  exact pow_ne_zero 2 nz (eq.trans (by rw [zero,Nat.cast_zero]))

end
end ACSP.Inversion.ProjectivePair.Cech
