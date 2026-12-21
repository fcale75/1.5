import ACSP.PairRotation
import ACSP.PellAdeles
import ACSP.FrameCurves
import ACSP.SplitUnitRatio

/-!
# Bounds for both families in a unitary frame

For a diagonal element, only the relative trace needs to be integral
at the place under consideration. The quadratic equation expresses
all positive and negative powers using integral coefficients.
-/
namespace ACSP.Arithmetic.Pair
open NumberField Hermitian Hermitian.QuaternionModel Module Topology IsDedekindDomain Filter
open Matrix Matrix.SpecialLinearGroup Hermitian.Form SplitSL
open scoped Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

theorem compact_powers {K A : Type} [Field K] [TopologicalSpace K] [Ring A] [TopologicalSpace A]
    [IsTopologicalRing A] (f : K →+* A) (ct : Continuous f) (O : Subring K)
    (cp : IsCompact (O : Set K)) (t : K) (ht : t ∈ O) (x : A) (eq : x*x = f t*x - 1) :
    InCompact (fun n : ℕ => x^n) := by
  have powers (n : ℕ) : ∃ a b : K, a ∈ O ∧ b ∈ O ∧ x^n = f a * x + f b := by
    induction n with
    | zero => exact ⟨0,1,O.zero_mem,O.one_mem,by simp⟩
    | succ n ih =>
      obtain ⟨a,b,ha,hb,e⟩ := ih
      refine ⟨a*t+b,-a,O.add_mem (O.mul_mem ha ht) hb,O.neg_mem ha,?_⟩
      rw [pow_succ,e,add_mul,mul_assoc,eq,mul_sub,mul_one,map_add,map_mul,map_neg,
        add_mul,mul_assoc]
      abel
  choose a b ha hb he using powers
  simp only [he]
  have ca : InCompact a := ⟨_,cp,ha⟩
  have cb : InCompact b := ⟨_,cp,hb⟩
  exact ((ca.image ct).mul (InCompact.constant _)).add (cb.image ct)

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) (v : HeightOneSpectrum (𝓞 F))
local notation "E" => QuadraticAlgebra F B.a 0
local notation "K" => v.adicCompletion F
local notation "A" => B.completed v
local notation "σ" => algebraMap F (v.adicCompletion F)
local notation "τ" => B.toLocal (σ)
local notation "φ" => RingHom.comp (τ) B.quad.toRingHom
local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

private theorem scalar_ct {L R : Type} [NontriviallyNormedField L] [NormedRing R]
    [NormedAlgebra L R] : Continuous (algebraMap L R) := continuous_algebraMap _ _

theorem bounded_unit (u : E) (one : u * star u = 1)
    (int : (σ) (u.re + u.re) ∈ v.adicCompletionIntegers F) :
    InCompact (fun n : ℕ => (φ) (u^n)) := by
  simp only [map_pow]
  have sum : algebraMap F E (u.re + u.re) = u + star u := by ext <;> simp
  have ext (t : F) : (φ) (algebraMap F E t) = algebraMap K A ((σ) t) := by
    change (τ) (B.quad _) = _
    rw [B.quad.commutes,B.local_scalar]
  apply compact_powers (algebraMap K A) scalar_ct (v.adicCompletionIntegers F).toSubring
    (isCompact_iff_compactSpace.mpr (FiniteIdeles.local_compact v)) _ int
  rw [← ext,sum,map_add,add_mul,← map_mul _ (star u),mul_comm (star u),one,map_one,add_sub_cancel_right]

variable {i j : Fin 3} (h : i ≠ j)

def Bounded (M : SpecialLinearGroup (Fin 3) E) : Prop :=
  ∀ k l, InCompact (fun n : ℕ => (φ) ((M^n).val k l))

theorem bounded_scaling (u : E) (one : u * star u = 1) (nt : u ≠ 0)
    (int : (σ) (u.re + u.re) ∈ v.adicCompletionIntegers F) :
    Bounded B v (diag2n h u nt) := by
  have inverse : u⁻¹ = star u := inv_eq_of_mul_eq_one_right one
  have a := bounded_unit B v u one int
  have b := bounded_unit B v (star u) (by rw [star_star,mul_comm,one]) (by simpa using int)
  intro k l
  simp only [SingleFactor.diag_power,diag2n_coe,diagonal_apply,← inv_pow,inverse]
  split_ifs <;> first | exact a | exact b | exact InCompact.constant _

theorem bounded_rotation {r : F} (u : QuadraticAlgebra F r 0) (one : u * star u = 1)
    (int : IsIntegral ℤ (u.re + u.re)) :
    Bounded B v (rotation (algebraMap F E) h u one) := by
  have ext (t : F) : (φ) (algebraMap F E t) = algebraMap K A ((σ) t) := by
    change (τ) (B.quad _) = _
    rw [B.quad.commutes,B.local_scalar]
  obtain ⟨a,b⟩ := Pell.bounded_coordinates (Pell.norm one) int v
  have ct : Continuous (algebraMap K A) := scalar_ct
  have c := a.image ct
  have d := b.image ct
  intro k l
  simp only [rotation_power,RingHom.mapMatrix_apply,Matrix.map_apply,ext,rot,pairBlock,
    Matrix.add_apply,single_apply]
  split_ifs <;> simp only [sub_eq_add_neg,map_add,map_mul] <;>
    repeat' first | exact InCompact.constant _ | exact c | exact d | apply InCompact.add | apply InCompact.mul

end
end ACSP.Arithmetic.Pair
