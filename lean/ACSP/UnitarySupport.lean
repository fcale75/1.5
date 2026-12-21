import ACSP.FramePowers
import ACSP.FrameSignature

/-!
# The split factor in a ternary unitary group with a second real place

At the distinguished embedding, every pair involving the first axis
has opposite signs. At the second embedding both coefficients are
positive. Hence the quadratic algebra for the rotation is a field.
-/
namespace ACSP.Arithmetic.Pair
open NumberField Hermitian Hermitian.QuaternionModel Module Topology IsDedekindDomain Filter
open Matrix Hermitian.Form SplitSL SingleFactor
open scoped Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) {d : Fin 3 → Fˣ} (z : B.PlaneFrame d) (b : Fin 3 → Fˣ)
    (gram : ∀ k l, (B.hermitian d).h (z.vectors k) (z.vectors l) =
      algebraMap F D ((gramMatrix b).val k l))
    {p : ℕ} [Fact p.Prime] (x : Place B ℚ_[p]) {i j : Fin 3} (h : i ≠ j)
local notation "E" => QuadraticAlgebra F B.a 0
local notation "T" => FiniteIsometries.factors B d
local notation "ρ" => FiniteIsometries.diagonal B d
local notation "H" => Subgroup.map ρ (specialGroup z)
local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

include gram in
theorem has_scaling : Scaling H (coordinates B z x) h := by
  have ext (a : F) : x.firstEmbedding (algebraMap F E a) = x.σ a := by
    change x.σ a + _ * x.σ 0 = x.σ a
    rw [map_zero,mul_zero,add_zero]
  obtain ⟨u,one,sm,int⟩ := Pell.unit_ratio x.σ x.firstEmbedding ext
  have nz : u ≠ 0 := left_ne_zero_of_mul_eq_one one
  have inv : star u = u⁻¹ := (inv_eq_of_mul_eq_one_right one).symm
  have nt : star u ≠ 0 := by rw [inv]; exact inv_ne_zero nz
  have unit : star u * star (star u) = 1 := by rw [star_star,mul_comm,one]
  have large : 1 < ‖x.firstEmbedding (star u)‖ := by
    rw [inv,map_inv₀,norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr ((map_ne_zero _).mpr nz))).mpr sm
  obtain ⟨g,hg,proj,bound⟩ := lift B z (SpecialLinearGroup.diag2n h (star u) nt) b gram x
    (scaling_unitary (algebraMap F E) h (fun k => (b k).val) _ nt unit)
  rw [map_scaling] at proj
  refine ⟨g,hg,_,_,large,proj,fun w ne => bound w ?_⟩
  exact bounded_scaling B w h _ unit nt (by simpa using int w ne)

include gram h in
theorem has_rotation {r : F} (scale : (b i).val = -r * (b j).val)
    (u : QuadraticAlgebra F r 0) (one : u * star u = 1)
    (int : IsIntegral ℤ (u.re + u.re)) (off : ∀ n : ℕ, 0 < n → (u^n).im ≠ 0) :
    Rotations H (coordinates B z x) i j := by
  let f := algebraMap F E
  let X := rotation f h u one
  obtain ⟨g,hg,proj,bound⟩ := lift B z X b gram x
    (unitary f h u one (WittFrame.fixed_scalar B) (fun k => (b k).val) scale)
  refine ⟨g,hg,_,proj,fun w => bound w (bounded_rotation B w h u one int),?_⟩
  intro n pos
  let ψ := x.firstEmbedding.comp f
  refine ⟨ψ (u^n).re,ψ (u^n).im,ψ (r * (u^n).im),(map_ne_zero ψ).mpr (off n pos),?_⟩
  have eq : SpecialLinearGroup.map x.firstEmbedding X = rotation ψ h u one := by
    apply Subtype.ext
    rfl
  rw [eq,rotation_power,rot,map_block]

include gram h in
theorem rotation_from_signs (σ τ : F →+* ℝ)
    (neg : σ (b 0).val < 0) (pos : ∀ k, k ≠ 0 → 0 < σ (b k).val)
    (other : ∀ k, 0 < τ (b k).val) (axis : i = 0 ∨ j = 0) :
    Rotations H (coordinates B z x) i j := by
  let r := -(b i).val / (b j).val
  have scale : (b i).val = -r * (b j).val := by
    unfold r
    rw [← neg_div,neg_neg,div_mul_cancel₀ _ (b j).ne_zero]
  have posr : 0 < σ r := by
    unfold r
    rw [map_div₀,map_neg]
    rcases axis with rfl|rfl
    · exact div_pos (neg_pos.mpr neg) (pos _ h.symm)
    exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (pos _ h)) neg
  have negr : τ r < 0 := by
    unfold r
    rw [map_div₀,map_neg]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (other i)) (other j)
  let : Fact (∀ t : F, t^2 ≠ r + 0*t) := ⟨by
    intro t eq
    rw [zero_mul,add_zero] at eq
    apply (not_le.mpr negr)
    rw [← eq,map_pow]
    exact sq_nonneg _⟩
  obtain ⟨u,one,int,off⟩ := Pell.solution σ posr
  exact has_rotation B z b gram x h scale u one int off

set_option maxHeartbeats 800000 in
theorem second_place {σ τ : F →+* ℝ} (diff : τ ≠ σ) {a : F}
    (sig : Signature (B.hermitian d) σ (basis D 0) a) :
    (x.subgroup z).map (((T).actions (FiniteIsometries.standard B d)).chart x).place.factor.incl ≤
      adelic ρ (specialGroup z) := by
  obtain ⟨c,hc,_,neg,pos,other⟩ := sig.frame z
  rintro _ ⟨g,hg,rfl⟩
  rw [← x.frame_range] at hg
  obtain ⟨X,rfl⟩ := hg
  exact support (Subgroup.map (FiniteIsometries.diagonal B d) (specialGroup z))
    (coordinates B z x) (inducing B z x) 0 (fun _ _ ne _ => has_scaling B z c hc x ne)
    (fun _ _ ne axis => rotation_from_signs B z c hc x ne σ τ neg pos (other τ diff) axis) X

end
end ACSP.Arithmetic.Pair
