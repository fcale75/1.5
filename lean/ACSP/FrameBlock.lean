import ACSP.FrameOpen

/-! # Coordinates on the part of a frame which is free to move -/
namespace ACSP.Arithmetic.RealIsometries
noncomputable section
open Hermitian Hermitian.QuaternionModel LocalIsometry Module Topology Set Filter
variable {D : Type} [NormedRing D] [StarRing D] [NormedAlgebra ℝ D]
    {I : Type} [Fintype I] [DecidableEq I]
    (B : QuaternionModel ℝ D) (d : I → ℝˣ)
local notation "V" => (I → D)
local notation "H" => B.hermitian d
local notation "G" => LocalIsometry B d
local notation "basis" => Pi.basisFun D I
variable (S : Finset I)

abbrev fixedOutside := {g : G // ∀ j ∉ S, act g (basis j) = basis j}

def origin : fixedOutside B d S := ⟨1,fun _ _ => rfl⟩

def pad (x : S → D) : V := fun j => if h : j ∈ S then x ⟨j,h⟩ else 0

omit [Fintype I] [StarRing D] [NormedAlgebra ℝ D] in
theorem pad_apply (x : S → D) (j : S) : pad S x j.val = x j := by
  simp [pad,j.property]

omit [Fintype I] [StarRing D] [NormedAlgebra ℝ D] in
theorem pad_injective : Function.Injective (pad (D := D) S) := by
  intro x y h
  funext j
  rw [← pad_apply S x j,← pad_apply S y j,h]

omit [Fintype I] [StarRing D] [NormedAlgebra ℝ D] in
theorem pad_ct : Continuous (pad (D := D) S) := by
  apply continuous_pi
  intro j
  by_cases h : j ∈ S
  · simpa [pad,h] using (continuous_apply (A := fun _ : S => D) (⟨j,h⟩ : S))
  simp [pad,h,continuous_const]

omit [DecidableEq I] in
theorem restrict_form (x : V) (hx : ∀ j ∉ S, x j = 0) :
    (B.hermitian (fun j : S => d j.val)).h (fun j => x j.val) (fun j => x j.val) = (H).h x x := by
  let f := fun j => x j * algebraMap ℝ D (d j).val * star (x j)
  exact (Finset.sum_attach S f).trans
    (Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by simp [f,hx j hj]))

variable (i : S)
local notation "X" => shell B (fun j : S => d j.val) i
local notation "E" => fixedOutside B d S
local notation "ax" => Pi.basisFun D I i.val

def vector (x : X) : V := pad S x.val

theorem vector_length (x : X) :
    (H).h (vector B d S i x) (vector B d S i x) = algebraMap ℝ D (d i.val).val := by
  rw [← restrict_form B d S _ (fun j hj => by simp [vector,pad,hj])]
  simpa only [vector,pad_apply] using x.property

theorem vector_perp (x : X) (j : I) (hj : j ∉ S) :
    (H).h (basis j) (vector B d S i x) = 0 := by
  rw [(H).symm,pair_axis]
  simp [vector,pad,hj]

theorem axis_length : (H).h ax ax = algebraMap ℝ D (d i.val).val := by
  rw [pair_axis]
  simp

theorem supported (g : E) (j : I) (hj : j ∉ S) : act g.val ax j = 0 := by
  have ne : j ≠ i.val := by rintro rfl; exact hj i.property
  have h : (H).h (act g.val ax) (act g.val (basis j)) = (H).h ax (basis j) :=
    (model B d g.val).property _ _
  rw [g.property j hj,pair_axis,pair_axis] at h
  have eq := ((d j).isUnit.map (algebraMap ℝ D)).mul_left_inj.mp h
  simpa [Pi.basisFun_apply,ne] using eq

def orbit (g : E) : X := ⟨fun j => act g.val ax j.val,by
  rw [restrict_form B d S _ (supported B d S i g)]
  exact ((model B d g.val).property ax ax).trans (axis_length B d S i)⟩

theorem orbit_eq (g : E) : vector B d S i (orbit B d S i g) = act g.val ax := by
  funext j
  by_cases h : j ∈ S
  · simp [vector,pad,h,orbit]
  rw [supported B d S i g j h]
  simp [vector,pad,h]

end
end ACSP.Arithmetic.RealIsometries
