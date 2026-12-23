import ACSP.HurwitzAdjoinPair

/-! # Recurrence for the number of complete symplectic frames -/
namespace ACSP.Hurwitz.SymplecticCount
noncomputable section
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
  (B : LinearMap.BilinForm F V)
variable {n : ℕ} (alt : B.IsAlt)

def frameNumber (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => ((q^(2*(n+1))-1) * q^(2*n+1)) * frameNumber q n

theorem empty_count : Nat.card (Frame B 0) = 1 := by
  have : Nonempty (Frame B 0) := ⟨⟨Fin.elim0,fun i => Fin.elim0 i⟩⟩
  exact Nat.card_unique

variable [Finite F] [Finite V]
include alt in
theorem frame_count (nd : LinearMap.SeparatingLeft B)
    (hv : Nat.card V = (Nat.card F)^(2*n)) :
    Nat.card (Frame B n) = frameNumber (Nat.card F) n := by
  classical
  induction n generalizing V with
  | zero => exact empty_count B
  | succ n ih =>
    let := Fintype.ofFinite (Pair B)
    have comp (e : Pair B) :
        Nat.card (Frame (B.restrict (perp B e)) n) = frameNumber (Nat.card F) n := by
      apply ih _ (perp_alt B e alt) (perp_nd B e alt nd)
      apply perp_card B e alt
      rw [hv,← pow_add,show 2*(n+1) = 2+2*n by omega]
    have hpair : Nat.card V = Nat.card F * (Nat.card F)^(2*n+1) := by
      rw [hv,← pow_succ',show 2*(n+1) = 2*n+1+1 by omega]
    rw [Nat.card_congr (splitFrame B alt n),Nat.card_sigma]
    simp_rw [comp]
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,
      pair_count B nd hpair,hv,frameNumber]

end
end ACSP.Hurwitz.SymplecticCount
