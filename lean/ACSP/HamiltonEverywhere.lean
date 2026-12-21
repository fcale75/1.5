import ACSP.HamiltonFromBinary
import ACSP.TernaryEverywhere

/-! # Recognizing the Hamilton algebra using the local norm tests at every place -/
namespace ACSP.LocalQuaternion
open ACSP.Hermitian Module
noncomputable section

open QuadraticForms QuaternionModel FiniteIdeles NumberField IsDedekindDomain
open scoped Quaternion
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D)
local notation "Pl" => HeightOneSpectrum (𝓞 F)

theorem three_everywhere
    (hd : B.definite) (same : ∀ v, B.divisionAt v ↔ hamiltonAt v) :
    Three (-B.a) (-B.b) (B.a*B.b) 3 := by
  refine ternary_everywhere (neg_ne_zero.mpr B.first_ne) (neg_ne_zero.mpr B.second_ne)
    (by norm_num)
    (fun σ => by rw [map_neg]; exact neg_pos.mpr (hd σ).1) (fun σ => by rw [map_ofNat]; norm_num) ?_
  intro v
  rw [map_neg,map_neg,map_mul,map_ofNat]
  exact local_three v ((map_ne_zero _).mpr B.first_ne) ((map_ne_zero _).mpr B.second_ne) (same v)

/-- The two global norm equations give anticommuting generators with
squares -3 and -2. The local tests use precisely the ramification of
Hamilton's algebra. -/
theorem invariants_everywhere : B.Invariants := by
  constructor
  intro hd same
  obtain ⟨i,pure,hi,ne⟩ := first_axis B (three_everywhere B hd same)
  obtain ⟨j,k,perp⟩ := Reversal.perpendicular B ne
  let d := B.nrd j
  have nd : d ≠ 0 := B.nrd_ne_zero (Units.mk0 j perp.np)
  have pos (σ : F →+* ℝ) : 0 < σ d := B.positive_norm hd (Units.mk0 j perp.np) σ
  have hj := pure_square B perp.sp
  have anti : j*i = -(i*j) := by rw [perp.pu,pure,neg_mul]
  apply second_axis B nd hi hj anti
  have total : Positive (2/d) := by
    intro σ
    rw [map_div₀,map_ofNat]
    exact div_pos (by norm_num) (pos σ)
  obtain ⟨x,y,h⟩ := norm_everywhere (d := (-3:F)) (by norm_num)
    (div_ne_zero two_ne_zero nd) total (fun v => by
      let σ := algebraMap F (v.adicCompletion F)
      have e := (change_parameters B σ nd hi hj anti).trans (same v)
      obtain ⟨x,y,h⟩ := local_ratio v ((map_ne_zero σ).mpr nd) e
      rw [map_neg,map_ofNat,map_div₀,map_ofNat]
      exact ⟨x,y,by rw [neg_mul,sub_neg_eq_add]; exact h⟩)
  rw [neg_mul,sub_neg_eq_add] at h
  exact ⟨x,y,h⟩

end
end ACSP.LocalQuaternion
