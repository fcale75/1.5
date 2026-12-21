import ACSP.MumfordCover

/-! # Euler characteristic downstairs when the index upstairs is one -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory LocalFrameMap Index Matrix
noncomputable section
variable {k : Type} [Field k] {T Z : Over (Spec (CommRingCat.of k))}
    {I Pic R : Type} [Fintype I] [DecidableEq I] [AddCommGroup Pic]
    [Ring R] {incl : Matrix I I ℤ →+* R}
    {D : PowerRR incl Pic} {U : Pic → T.left.Modules}
    (M : MumfordCover T Z D U)

def MumfordCover.euler (L : Z.left.Modules) : ℤ :=
  ∑ n ∈ Finset.range M.bound, (-1 : ℤ)^n * (M.h L n : ℤ)

theorem MumfordCover.euler_one (f : T ⟶ Z)
    (cover : IsFinite f.left ∧ Etale f.left ∧ Surjective f.left)
    (L : Z.left.Modules) (line : locallyFreeOne L) (d : Pic)
    (up : Nonempty ((Scheme.Modules.pullback f.left).obj L ≅ U d))
    (idx : ∀ P : Polynomial ℝ, (∀ t : ℕ, P.eval (t : ℝ) =
      (D.χ (t • D.principal + d) : ℝ)) → P.eval 0 ≠ 0 ∧ positiveRoots P = 1) :
    M.euler L ≠ 0 ∧ M.euler L = -(M.h L 1 : ℤ) := by
  obtain ⟨P,eval⟩ := M.polynomial d
  obtain ⟨nz,one⟩ := idx P eval
  have van := M.index f cover.1 cover.2.1 cover.2.2 L line d up P eval nz
  rw [one] at van
  have zero (n : ℕ) (ne : n ≠ 1) : M.h L n = 0 := (M.vanish L line n).mpr (van n ne)
  have nonzero : M.euler L ≠ 0 := by
    intro bad
    have scale : D.χ d = (M.degree f : ℤ) * M.euler L :=
      M.scale f cover.1 cover.2.1 cover.2.2 L line d up
    apply nz
    simpa [scale,bad] using eval 0
  refine ⟨nonzero,?_⟩
  have mem : 1 ∈ Finset.range M.bound := by
    by_contra h
    apply nonzero
    exact Finset.sum_eq_zero (fun n hn => by
      rw [zero n (fun eq => h (eq ▸ hn)),Nat.cast_zero,mul_zero])
  unfold MumfordCover.euler
  rw [Finset.sum_eq_single_of_mem 1 mem]
  · simp
  intro n _ ne
  rw [zero n ne,Nat.cast_zero,mul_zero]

end
end ACSP.Inversion.ProjectivePair.Cech
