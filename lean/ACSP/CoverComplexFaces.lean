import ACSP.CoverComplex

namespace ACSP.Polarization.Finiteness.CoverComplex
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Inversion.ProjectivePair.Cech
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {k : Type} [Field k] {X : Scheme.{0}} {ι : Type} [DecidableEq ι]
    (p : X ⟶ Spec (CommRingCat.of k)) (W : ι → X.Opens) (M : X.Modules)

/-- Cardinality indexing includes sections on the whole scheme in degree zero. -/
def faces (n : ℕ) : Submodule k (family p W M) where
  carrier := {x | ∀ J : Finset ι, J.card ≠ n → x J = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy J h
    rw [Pi.add_apply,hx J h,hy J h,zero_add]
  smul_mem' := by
    intro c x hx J h
    rw [Pi.smul_apply,hx J h,smul_zero]

def cycles (n : ℕ) := faces p W M n ⊓ LinearMap.ker (diff p W M)

def boundaries (n : ℕ) := (faces p W M n).map (diff p W M)

def finite (n : ℕ) := FiniteModulo (cycles p W M (n+1))
  (if n = 0 then ⊥ else boundaries p W M n)

theorem diff_faces (n : ℕ) {x : family p W M} (hx : x ∈ faces p W M n) :
    diff p W M x ∈ faces p W M (n+1) := by
  intro J h
  apply Finset.sum_eq_zero
  intro i hi
  have e : (J.erase i).card ≠ n := by
    have t := Finset.card_pos.mpr (show J.Nonempty from ⟨i,hi⟩)
    rw [Finset.card_erase_of_mem hi]
    omega
  unfold entry
  rw [hx _ e,map_zero]

theorem on_faces {n : ℕ} (x : family p W M) (hx : x ∈ faces p W M n)
    (h : ∀ J : Finset ι, J.card = n+1 → diff p W M x J = 0) :
    x ∈ cycles p W M n := by
  refine ⟨hx,show diff p W M x = 0 from ?_⟩
  funext J
  by_cases e : J.card = n+1
  · exact h J e
  · exact diff_faces p W M n hx J e

end
end ACSP.Polarization.Finiteness.CoverComplex
