import ACSP.HamiltonSecondGenerator
import ACSP.LocalHamiltonRatio

/-! # Recognition of the Hamilton algebra from binary reciprocity -/
namespace ACSP.LocalQuaternion
open ACSP.Hermitian Module
noncomputable section

open QuadraticForms QuaternionModel FiniteIdeles NumberField IsDedekindDomain
open scoped Quaternion
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D)
local notation "Pl" => HeightOneSpectrum (𝓞 F)

theorem global_three (pr : PrimeApproximation F) (binary : BinaryPrinciple F)
    (hd : B.definite) (same : ∀ v, B.divisionAt v ↔ hamiltonAt v) :
    Three (-B.a) (-B.b) (B.a*B.b) 3 := by
  refine ternary pr binary (neg_ne_zero.mpr B.first_ne) (neg_ne_zero.mpr B.second_ne)
    (mul_ne_zero B.first_ne B.second_ne) (by norm_num)
    (fun σ => by rw [map_neg]; exact neg_pos.mpr (hd σ).1) (fun σ => by rw [map_ofNat]; norm_num) ?_
  intro v
  rw [map_neg,map_neg,map_mul,map_ofNat]
  exact local_three v ((map_ne_zero _).mpr B.first_ne) ((map_ne_zero _).mpr B.second_ne) (same v)

/-- The two global norm equations give anticommuting generators with
squares -3 and -2. The local tests use precisely the ramification of
Hamilton's algebra. -/
theorem invariants_of_binary {P : FrobeniusPlaces F} (cft : ClassFieldTheory P)
    (binary : BinaryPrinciple F) : B.Invariants := by
  constructor
  intro hd same
  have pr := prime_approximation cft
  obtain ⟨i,pure,hi,ne⟩ := first_axis B (global_three B pr binary hd same)
  obtain ⟨j,k,perp⟩ := Reversal.perpendicular B ne
  let d := B.nrd j
  have nd : d ≠ 0 := B.nrd_ne_zero (Units.mk0 j perp.np)
  have pos (σ : F →+* ℝ) : 0 < σ d := B.positive_norm hd (Units.mk0 j perp.np) σ
  have hj := pure_square B perp.sp
  have anti : j*i = -(i*j) := by rw [perp.pu,pure,neg_mul]
  apply second_axis B nd hi hj anti
  obtain ⟨q,_⟩ := pr ∅ (fun _ => 1)
  have total : Positive (2/d) := by
    intro σ
    rw [map_div₀,map_ofNat]
    exact div_pos (by norm_num) (pos σ)
  have equation : Two 1 3 (2/d) := by
    refine binary 1 3 (2/d) one_ne_zero (by norm_num) (div_ne_zero two_ne_zero nd)
      (fun σ => by simp) total q ?_
    intro v _
    let σ := algebraMap F (v.adicCompletion F)
    have e := (change_parameters B σ nd hi hj anti).trans (same v)
    obtain ⟨x,y,h⟩ := local_ratio v ((map_ne_zero σ).mpr nd) e
    rw [map_one,map_ofNat,map_div₀,map_ofNat]
    exact ⟨x,y,by rw [one_mul]; exact h⟩
  obtain ⟨x,y,h⟩ := equation
  exact ⟨x,y,by rwa [one_mul] at h⟩

end
end ACSP.LocalQuaternion

