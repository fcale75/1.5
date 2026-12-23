import ACSP.SnapperAdditivity
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Inversion.ProjectivePair.Cech Module
noncomputable section
set_option maxHeartbeats 2400000
attribute [local instance] hasExtForEuler
variable {k : Type} [Field k] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k))
    {S : ShortComplex X.Modules} (e : S.ShortExact)

variable {M N : X.Modules} {p} {d : ℕ}

theorem zero_group (p : X ⟶ Spec (CommRingCat.of k)) (h : IsZero M) (n : ℕ) :
    Subsingleton (sheafGroup p M n) := by
  have z : (𝟙 ((additiveSheaf X).obj M)) = 0 :=
    by rw [← (additiveSheaf X).map_id,h.eq_of_src (𝟙 M) 0,(additiveSheaf X).map_zero]
  have hz (x : higherExt M n) : x = 0 := by
    have e := Ext.comp_mk₀_id x
    rw [z,Ext.mk₀_zero,Ext.comp_zero] at e
    exact e.symm
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem bounded_zero (h : IsZero M) : bounded p d M := by
  refine ⟨fun n => ?_,fun n _ => zero_group p h n⟩
  have := zero_group p h n
  infer_instance

theorem euler_zero (h : IsZero M) : coherentEuler p d M = 0 := by
  apply Finset.sum_eq_zero
  intro n _
  have := zero_group p h n
  rw [dimension,finrank_zero_of_subsingleton,Nat.cast_zero,mul_zero]

theorem bounded.sum (a : bounded p d M) (b : bounded p d N) : bounded p d (M ⊞ N) :=
  bounded.middle (ShortComplex.Splitting.ofHasBinaryBiproduct M N).shortExact a b

theorem sum_euler (a : bounded p d M) (b : bounded p d N) :
    coherentEuler p d (M ⊞ N) = coherentEuler p d M + coherentEuler p d N :=
  (additive (ShortComplex.Splitting.ofHasBinaryBiproduct M N).shortExact a (a.sum b)).symm

end
end ACSP.Polarization.Snapper
