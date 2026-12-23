import ACSP.CurveHeightDetection
import ACSP.CurveHeightBox

/-! # Rank at most four for any ring of endomorphisms acting rationally on x -/
namespace ACSP.Inversion.HamiltonCurve.Abscissa
open WeierstrassCurve Polynomial Filter
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2]

variable [IsAlgClosed k]

theorem rank_four (S : Subring (AddMonoid.End (Points k)))
    (rat : ∀ x : S, RationalX x.val) : Module.rank ℤ S ≤ 4 := by
  by_contra! large
  have five : (↑(5:ℕ) : Cardinal) ≤ Module.rank ℤ S := by
    have h := Cardinal.natCast_add_one_le_iff.mpr
      (show (↑(4:ℕ) : Cardinal) < Module.rank ℤ S by simpa using large)
    norm_num at h ⊢
    exact h
  obtain ⟨x,ind⟩ := Module.le_rank_iff.mp five
  obtain ⟨C,bd⟩ := box_height S rat x
  obtain ⟨p,L,hp,odd,small,big⟩ := box_size C
  let w : (Fin 5 → Fin L) → S := fun a => ∑ i, (a i).val • x i
  have inj : Function.Injective w := by
    intro a b e
    have eq : ∑ i, ((↑(a i).val : ℤ) - ↑(b i).val) • x i = 0 := by
      simp only [sub_smul,natCast_zsmul,Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr e
    funext i
    apply Fin.ext
    exact Int.ofNat_injective (sub_eq_zero.mp (Fintype.linearIndependent_iff.mp ind _ eq i))
  have cap := detection hp odd (fun i => (w i).val) (Subtype.val_injective.comp inj)
    _ small (bd L)
  rw [Nat.card_fun,Nat.card_fin,Nat.card_fin] at cap
  exact big.not_ge cap

end
end ACSP.Inversion.HamiltonCurve.Abscissa
