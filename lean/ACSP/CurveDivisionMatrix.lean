import ACSP.CurveDivisionKernel

/-! # Compatible integral coordinates for any endomorphism on the division points -/
namespace ACSP.Inversion.HamiltonCurve
open Module Filter Topology
open scoped Classical Matrix
noncomputable section
variable {k : Type} [Field k] [CharP k 2]
    {p : ℕ}

namespace DivisionBasis
variable (T : DivisionBasis k p)


variable [hp : Fact p.Prime] [IsAlgClosed k]

theorem coordinates (odd : Odd p) (n : ℕ) (P : Points k) (h : p^n • P = 0) :
    ∃ z : Fin 2 → ℤ, T.combine n z = P := by
  have count := torsion_card k (odd.pow (n := n))
  have : Finite {P : Points k // p^n • P = 0} := by
    apply (Nat.card_pos_iff.mp _).2
    rw [count]
    exact pow_pos (pow_pos hp.out.pos _) _
  let f : (Fin 2 → ZMod (p^n)) → {P : Points k // p^n • P = 0} :=
    fun x => ⟨T.combine n (fun i => (x i).val),T.killed n _⟩
  have inj : Function.Injective f := by
    intro x y e
    have eq := (T.same n (fun i => (x i).val) (fun i => (y i).val)).mp (congrArg Subtype.val e)
    funext i
    have div := eq i
    rw [← Int.natCast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,
      Int.cast_natCast,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,sub_eq_zero] at div
    exact div
  have onto := ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj,by
    rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod,count]⟩).2
  obtain ⟨x,hx⟩ := onto ⟨P,h⟩
  exact ⟨fun i => (x i).val,congrArg Subtype.val hx⟩

theorem row (odd : Odd p) (g : AddMonoid.End (Points k)) (i : Fin 2) :
    ∃ z : ℕ → Fin 2 → ℤ, (∀ n, T.combine n (z n) = g (T.e n i)) ∧
      ∀ j n, (p : ℤ)^n ∣ z (n+1) j - z n j := by
  have killed (n : ℕ) : p^n • g (T.e n i) = 0 := by
    rw [← map_nsmul]
    have h := T.down n 0 i
    rw [zero_add,T.zero] at h
    rw [h,map_zero]
  choose z hz using fun n => T.coordinates odd n _ (killed n)
  refine ⟨z,hz,fun j n => (T.same n _ _).mp ?_ j⟩
  rw [← T.down_sum 1 n (z (n+1)),hz,hz,pow_one,← map_nsmul,T.step]

end DivisionBasis
end
end ACSP.Inversion.HamiltonCurve
