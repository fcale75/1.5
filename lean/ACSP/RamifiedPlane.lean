import ACSP.PlaneRows
import ACSP.CompletedDivision
import ACSP.TransvectionCenter
import ACSP.SquareClasses
import ACSP.DefiniteNorm

/-!
# An isotropic vector over the ramified completion

For n large, 1 − p^n is a local square. Its negative is positive
at every real place and so is a rational quaternion norm. The two
entries of length one in the plane now give an isotropic vector.
-/
namespace ACSP.OddDivision.CompletedDivision
open Hermitian Hermitian.QuaternionModel Cayley.Double Topology Filter
open scoped Matrix
noncomputable section

variable {F D K : Type} [Field F] [CharZero F] [DivisionRing D] [Algebra F D] [StarRing D]
    [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    {B : QuaternionModel F D} (R : CompletedDivision B K)

theorem positive_opposite (σ : F →+* K) {p : ℕ} (prime : p.Prime) (small : ‖(p:K)‖ < 1) :
    ∃ a : F, a ≠ 0 ∧ (∀ ξ : F →+* ℝ, 0 < ξ a) ∧
      ∃ u : K, u ≠ 0 ∧ σ a + u^2 = 0 := by
  have lim : Tendsto (fun n : ℕ => (1:K) - p^n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:K))).sub
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one small)
  obtain ⟨n,⟨u,nu,h⟩,hn⟩ := ((lim.eventually (LocalPower.square_near one_ne_zero)).and
    (eventually_gt_atTop 0)).exists
  rw [one_mul] at h
  have big : 1 < p^n := one_lt_pow₀ prime.one_lt hn.ne'
  refine ⟨(p:F)^n - 1,sub_ne_zero.mpr ?_,?_,u,nu,?_⟩
  · exact_mod_cast big.ne'
  · intro ξ
    rw [map_sub,map_one,map_pow,map_natCast,sub_pos]
    exact_mod_cast big
  · rw [map_sub,map_one,map_pow,map_natCast,← h]
    ring

variable [IsUltrametricDist K]

theorem plane_normal (d : Fˣ) (norm : B.NormTheorem) {p : ℕ}
    (prime : p.Prime) (odd : Odd p) (small : ‖(p:K)‖ < 1) :
    CentralOrFull ((R.ramified prime odd small).group (rowWeights d)) := by
  obtain ⟨a,na,pos,u,nu,eq⟩ := positive_opposite R.σ prime small
  obtain ⟨x,hx⟩ := norm a na pos
  let t := algebraMap K R.Carrier
  let y : R.Carrier := B.toLocal R.σ x
  have hy : y * star y = t (R.σ a) := by
    change B.toLocal R.σ x * star (B.toLocal R.σ x) = algebraMap K (B.Local R.σ) _
    rw [← local_star,← map_mul,← B.nrd_scalar,hx,B.local_scalar]
  apply Isotropic.normal
  refine ⟨![0,y,t u],?_,?_⟩
  · change (R.model.hermitian (localDiagonal (rowWeights d) R.σ)).h ![0,y,t u] ![0,y,t u] = 0
    have hs : star (t u) = t u := R.model.star_scalar u
    simp [hermitian,Fin.sum_univ_three,localDiagonal,rowWeights,hy,hs]
    rw [← pow_two,← map_pow,← map_add,eq,map_zero]
  · intro h
    have hu : t u = 0 := congrFun h 2
    exact nu ((map_eq_zero_iff t t.injective).mp hu)

end
end ACSP.OddDivision.CompletedDivision
