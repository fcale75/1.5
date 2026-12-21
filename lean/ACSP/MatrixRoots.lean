import ACSP.LocalPower
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Roots in the split groups at the auxiliary place

For SL use uniqueness of a scalar root near one on the determinant.
For Sp the inverse and the symplectic adjoint give two nearby roots
of the same matrix. Hence the new matrix preserves the form.
-/
namespace ACSP.LocalPower
open Filter Topology Matrix
open scoped Matrix Matrix.Norms.Operator

def AtOne (G : Type*) [Monoid G] [TopologicalSpace G] : Prop :=
  ∀ m : ℕ, 0 < m → ∀ U ∈ 𝓝 (1:G), ∀ᶠ x in 𝓝 (1:G), ∃ y ∈ U, y^m = x

variable (K : Type*) [NontriviallyNormedField K] [CharZero K]

include K in
theorem of_embedding {A G : Type*} [NormedRing A] [NormedAlgebra K A] [CompleteSpace A]
    [Monoid G] [TopologicalSpace G] (f : G → A)
    (emb : IsEmbedding f) (one : f 1 = 1) (pow : ∀ g m, f (g^m) = (f g)^(m : ℕ))
    {P : A → Prop} (image : ∀ y, P y ↔ y ∈ Set.range f)
    (closed : ∀ m : ℕ, 0 < m → ∀ᶠ y in 𝓝 (1:A), P (y^m) → P y) : AtOne G := by
  intro m hm U hU
  rw [emb.isInducing.nhds_eq_comap,one,mem_comap] at hU
  obtain ⟨V,hV,sub⟩ := hU
  have ct := emb.continuous.tendsto 1
  rw [one] at ct
  filter_upwards [ct.eventually (roots K hm (closed m hm) hV)] with x hx
  obtain ⟨_,hy,py,eq⟩ := hx ((image _).mpr ⟨x,rfl⟩)
  obtain ⟨y,rfl⟩ := (image _).mp py
  exact ⟨y,sub hy,emb.injective ((pow _ _).trans eq)⟩

variable (I : Type*) [Fintype I] [DecidableEq I] [CompleteSpace K]

theorem specialLinear : AtOne (SpecialLinearGroup I K) := by
  have := FiniteDimensional.complete K (Matrix I I K)
  apply of_embedding K (P := fun a : Matrix I I K => a.det = 1)
    (fun g : SpecialLinearGroup I K => g.val) ⟨IsInducing.subtypeVal,Subtype.val_injective⟩ rfl
    SpecialLinearGroup.coe_pow
  · intro a
    exact ⟨fun h => ⟨⟨a,h⟩,rfl⟩,by rintro ⟨g,rfl⟩; exact g.property⟩
  intro m hm
  exact equalizer K (f := det) (g := fun _ => (1:K)) hm
    continuous_id.matrix_det.continuousAt continuousAt_const det_one rfl
    (fun a => det_pow a m) (fun _ => (one_pow m).symm)

local notation "Mat" => Matrix (I ⊕ I) (I ⊕ I) K

def adj (a : Mat) : Mat := J I K * aᵀ * (-J I K)

omit [CharZero K] [CompleteSpace K] in
theorem adj_one : adj K I 1 = 1 := by
  rw [adj,transpose_one,mul_one,mul_neg,J_squared,neg_neg]

omit [CharZero K] [CompleteSpace K] in
theorem adj_pow (a : Mat) (m : ℕ) : adj K I (a^m) = (adj K I a)^m := by
  induction m with
  | zero => rw [pow_zero,pow_zero,adj_one]
  | succ m ih =>
    rw [pow_succ,pow_succ',← ih]
    unfold adj
    rw [transpose_mul,← mul_assoc,← mul_assoc,← mul_assoc,
      mul_assoc _ (-J I K),neg_mul,J_squared,neg_neg,mul_one]

theorem symplectic : AtOne (symplecticGroup I K) := by
  have := FiniteDimensional.complete K Mat
  let H := symplecticGroup I K
  apply of_embedding K (P := fun a : Mat => a ∈ H) H.subtype
    ⟨IsInducing.subtypeVal,Subtype.val_injective⟩ rfl (map_pow H.subtype)
  · intro a
    exact ⟨fun h => ⟨⟨a,h⟩,rfl⟩,by rintro ⟨g,rfl⟩; exact g.property⟩
  intro m hm
  have c : Continuous (adj K I) :=
    (continuous_const.mul continuous_id.matrix_transpose).mul continuous_const
  have eq := equalizer K (g := Ring.inverse) hm c.continuousAt
    (NormedRing.inverse_continuousAt (1 : Matˣ)) (adj_one K I) (Ring.inverse_one _)
    (fun a => adj_pow K I a m) (fun a => (Ring.inverse_pow a m).symm)
  filter_upwards [eq,Units.nhds (1:Matˣ)] with a e ha h
  have un : IsUnit a := ha
  have same : adj K I a = Ring.inverse a := by
    apply e
    apply (un.pow m).mul_right_inj.mp
    rw [Ring.mul_inverse_cancel _ (un.pow m),adj,← mul_assoc,← mul_assoc,
      SymplecticGroup.mem_iff.mp h,mul_neg,J_squared,neg_neg]
  have good : a * adj K I a = 1 := by rw [same,Ring.mul_inverse_cancel _ un]
  apply SymplecticGroup.mem_iff.mpr
  have b := congrArg (fun z : Mat => z * J I K) good
  simp only [adj,mul_assoc,neg_mul,J_squared,neg_neg,mul_one,one_mul] at b
  rwa [mul_assoc]

end ACSP.LocalPower
