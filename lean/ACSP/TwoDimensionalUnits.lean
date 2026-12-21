import ACSP.PrincipalImage

/-! # Two-dimensional representations at an odd quaternion division place

Choose a principal norm-one element closest to 1 with nontrivial
image A. All principal units commute with A in the representation,
including every conjugate of the chosen element. Since A has odd
order and is conjugate to its inverse, it is nonscalar. Its eigenlines
are preserved by all principal units and all squares. But A is the
image of a commutator of two such elements, so it fixes each eigenvector.
-/
namespace ACSP.OddDivision
open ClassSet Hermitian IsUltrametricDist
noncomputable section
variable {D : Type} [NormedDivisionRing D] [IsUltrametricDist D]
open Module
open scoped commutatorElement
variable {k V : Type} [Field k] [CharZero k] [IsAlgClosed k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V]

omit [CharZero k] [IsAlgClosed k] [FiniteDimensional k V] in
theorem line_commutator {v : V} {P Q : V ≃ₗ[k] V}
    (hp : ∃ t : k, t • v = P v) (hq : ∃ t : k, t • v = Q v) :
    (⁅P,Q⁆ : V ≃ₗ[k] V) v = v := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hq
  have eq : (Q*P) v = (P*Q) v := by
    rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,← ha,← hb,map_smul,map_smul,
      ← ha,← hb,smul_comm]
  have nz : a*b ≠ 0 ∨ v = 0 := by
    by_cases z : v = 0
    · exact Or.inr z
    left
    intro zero
    have h : (Q*P) v = 0 := by
      rw [LinearEquiv.mul_apply,← ha,map_smul,← hb,← mul_smul,zero,zero_smul]
    exact z ((Q*P).injective (h.trans (map_zero _).symm))
  rcases nz with h|rfl
  · have act : (⁅P,Q⁆ : V ≃ₗ[k] V) ((Q*P) v) = (Q*P) v := by
      rw [← LinearEquiv.mul_apply,show (⁅P,Q⁆ : V ≃ₗ[k] V)*(Q*P) = P*Q by
        rw [commutatorElement_def]; group,eq]
    rw [LinearEquiv.mul_apply Q,← ha,map_smul Q,← hb,← mul_smul,map_smul] at act
    simpa only [inv_smul_smul₀ h] using congrArg ((a*b)⁻¹ • ·) act
  exact map_zero _

variable [StarRing D] [NormedStarGroup D] [ProperSpace D] {K : Type}
    [Field K] [Algebra K D] (B : QuaternionModel K D)

theorem principal_trivial (π : Dˣ →* V ≃ₗ[k] V) (op : IsOpen (π.ker : Set Dˣ))
    (dim : finrank k V ≤ 2) {p : ℕ} (odd : Odd p) (small : ‖(p:D)‖ < 1)
    {d : Dˣ} (hd : d ∈ principalUnits D) (one : B.normUnits d = 1) : π d = 1 := by
  by_contra bad
  obtain ⟨a,ha,ne,⟨r,rev⟩,central,g,u,hg,hu,comm⟩ :=
    principal_image B π op (two_unit odd small) one hd bad
  obtain ⟨n,hn,per⟩ := principal_period π op odd small ha
  obtain ⟨c,v,nv,ev,moved⟩ := moved_eigenvector ne hn.pos per
  have ns : ¬ ∀ x, π a x = c • x := by
    intro sc
    have eq : π r * π a = π a * π r := by
      ext x
      rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,sc,sc,map_smul]
    have h := congrArg π rev
    rw [map_mul,map_mul,map_inv,eq,mul_left_inj] at h
    have sq1 : π a ^ 2 = 1 := by rw [sq]; exact (congrArg (· * π a) h).trans (inv_mul_cancel _)
    obtain ⟨m,rfl⟩ := hn
    rw [pow_succ,pow_mul,sq1,one_pow,one_mul] at per
    exact ne per
  have conj (b : Dˣ) : Commute (π a) ((π b)⁻¹ * π a * π b) := by
    rw [← map_inv,← map_mul,← map_mul]
    exact central _ (principal_conjugate b ha)
  have h : ∃ t : k, t • v = π g v := by
    rcases hg with h|⟨b,rfl⟩
    · exact commuting_line dim nv ev ns _ (central _ h)
    rw [map_pow]
    exact square_line dim nv ev ns _ (conj b) (by simpa only [map_inv,inv_inv] using conj b⁻¹)
  apply moved
  rw [comm]
  exact line_commutator h (commuting_line dim nv ev ns _ (central _ hu))

end
end ACSP.OddDivision
