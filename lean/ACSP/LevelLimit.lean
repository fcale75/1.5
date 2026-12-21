import ACSP.Levels
import Mathlib.Algebra.Colimit.Module

/-!
# The direct limit at congruence levels

The coefficient field can be infinite. All characters in this file are
locally constant on subgroups of the profinite completion.
-/
namespace ACSP.Levels
open Kernel Module
open scoped Classical

variable {E A : Type*} [Group E] [Group A] [TopologicalSpace E] [TopologicalSpace A]
    (p : E →* A) (k : Type*) [Field k]

abbrev At (U : (OpenSubgroup A)ᵒᵈ) := V (pre p (OrderDual.ofDual U)) k

def refineTo (U W : (OpenSubgroup A)ᵒᵈ) (h : U ≤ W) : At p k U →ₗ[k] At p k W :=
  restrict (Subgroup.comap_mono h)

noncomputable abbrev Limit := Module.DirectLimit (At p k) (refineTo p k)

noncomputable def evaluate : Limit p k →ₗ[k] V p.ker k :=
  Module.DirectLimit.lift k _ (At p k) (refineTo p k)
    (fun U => restrict (ker_le p (OrderDual.ofDual U))) (by intros; rfl)

theorem evaluate_of (U : (OpenSubgroup A)ᵒᵈ) (x : At p k U) :
    evaluate p k (Module.DirectLimit.of k _ (At p k) (refineTo p k) U x) =
      restrict (ker_le p (OrderDual.ofDual U)) x :=
  Module.DirectLimit.lift_of _ _ x

variable [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E]

theorem bijective (op : IsOpenMap p) : Function.Bijective (evaluate p k) := by
  constructor
  · intro z z' hz
    obtain ⟨U,x,y,rfl,rfl⟩ := Module.DirectLimit.exists_of₂ z z'
    rw [evaluate_of,evaluate_of] at hz
    have hz' : restrict (ker_le p (OrderDual.ofDual U)) (x-y) = 0 := by
      rw [map_sub,hz,sub_self]
    obtain ⟨W,le,zero⟩ := (eventually_zero op (x-y)).mp hz'
    let w := OrderDual.toDual W
    have h : U ≤ w := le
    have eq : refineTo p k U w h x = refineTo p k U w h y :=
      sub_eq_zero.mp ((map_sub (refineTo p k U w h) x y).symm.trans zero)
    exact (Module.DirectLimit.of_f (hij := h)).symm.trans
      ((congrArg (Module.DirectLimit.of k _ (At p k) (refineTo p k) w) eq).trans
        Module.DirectLimit.of_f)
  · intro f
    obtain ⟨U,F,rfl⟩ := extend op f
    exact ⟨_,evaluate_of p k (OrderDual.toDual U) F⟩

noncomputable def equivalence (op : IsOpenMap p) : Limit p k ≃ₗ[k] V p.ker k :=
  LinearEquiv.ofBijective (evaluate p k) (bijective p k op)

end ACSP.Levels
