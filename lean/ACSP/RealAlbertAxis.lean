import ACSP.RealCornerFiber
import ACSP.RealCornerSphere
import ACSP.QuaternionTopology

/-! # Simple connectedness of the real stabilizer of the last diagonal idempotent -/
namespace ACSP.Cayley.Double.Corner
open Matrix Entries Module
open scoped Matrix Matrix.Norms.Elementwise LocalAlbert
noncomputable section
attribute [local instance] LocalAlbert.group
variable {O : Type} [NormedEntries O] [NormedSpace ℝ O] [StarRing O]
    [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] [FiniteDimensional ℝ O] [Nontrivial O]
    {d : ℝˣ} {S : ScalarStar ℝ O} (M : Composition ℝ O)
    (dim : finrank ℝ O = 8) (pos : ∀ x : O, x ≠ 0 → 0 < M.norm x)
local notation "J" => space (weights d) S
local notation "G" => automorphisms (weights d) S
local notation "e" => (fun i : Fin 3 => (axisIn i 1 : J))
local notation "Q" => form M
local notation "V" => (ℝ × O)
variable (W : Submodule ℝ (ℝ × O))
local notation "N" => LinearMap.BilinForm.orthogonal (form M) W
local notation "X" => cornerSphere M W
local notation "E" => frameFix d S W


open Hermitian Hermitian.QuaternionModel
variable (d S)
section
variable {D : Type} [NormedRing D] [StarRing D] [NormedAlgebra ℝ D]
    [FiniteDimensional ℝ D] [ContinuousStar D] (B : QuaternionModel ℝ D)
    (C : Coordinates ℝ D O) (ha : B.a < 0) (hb : B.b < 0) (nc : C.c ≠ 0)

omit [FiniteDimensional ℝ O] [Nontrivial O] [FiniteDimensional ℝ D] [ContinuousStar D] in
theorem frame_five : frameFix d S (cornerSpace C) = Local.fixesFive C d S := by
  ext g
  exact ⟨fun h => h.2,fun h => ⟨diff_axes g ((Local.fixesFive_iff C g).mp h).1 2,h⟩⟩

include dim pos ha hb nc in
theorem frame_simply (U : Submodule ℝ (ℝ × O)) (sub : U ≤ cornerSpace C) :
    SimplyConnectedSpace (frameFix d S U) := by
  by_cases full : U = cornerSpace C
  · rw [full,frame_five]
    exact Local.five_simply B d C M S ha hb nc
  obtain ⟨x,hx,nx⟩ := unit_extension M pos U (lt_of_le_of_ne sub full)
  have base := cornerSphere_simply M pos U B C sub
  apply frame_step d S M dim pos U x base
  have up : U ⊔ Submodule.span ℝ {x.val.val} ≤ cornerSpace C :=
    sup_le sub (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))
  exact frame_simply _ up
termination_by finrank ℝ (ℝ × O) - finrank ℝ U
decreasing_by
  have lt : U < U ⊔ Submodule.span ℝ {x.val.val} :=
    lt_of_le_not_ge le_sup_left fun h => nx
      (h (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))))
  have lt' := Submodule.finrank_lt_finrank_of_lt lt
  have le := (U ⊔ Submodule.span ℝ {x.val.val} : Submodule ℝ (ℝ × O)).finrank_le
  omega

end

attribute [local instance] Regular.normed Regular.algebra Regular.conjugation

include dim pos in
theorem last_axis_simply : SimplyConnectedSpace {g : G // g.val (e 2) = e 2} := by
  have ani (x) (hx : x ≠ 0) : M.norm x ≠ 0 := (pos x hx).ne'
  obtain ⟨P,a,b,_,_⟩ := Composition.containing_pair dim ani 0 0
  obtain ⟨C,_,nc⟩ := P.doubling dim (Composition.trace_regular ani) a b
  have neg (x : O) (h : -M.norm x ≠ 0) : -M.norm x < 0 := by
    apply neg_neg_of_pos
    apply pos
    intro z
    apply h
    rw [z,show M.norm 0 = 0 by simpa using M.norm_smul 0 0,neg_zero]
  have fix := frame_simply d S M dim pos P.model C (neg P.i a) (neg P.j b) nc ⊥ bot_le
  have eq : frameFix d S ⊥ = {g : G | g.val (e 2) = e 2} := by
    ext g
    exact ⟨fun h => h.1,fun h => ⟨h,by simp⟩⟩
  rw [eq] at fix
  exact fix

end
end ACSP.Cayley.Double.Corner
