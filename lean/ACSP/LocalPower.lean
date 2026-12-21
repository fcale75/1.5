import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Algebra.GroupWithZero.Commute
import Mathlib.Algebra.Ring.GeomSum

/-!
# Roots near the identity in a complete normed algebra

The derivative of the power map at one is scalar multiplication by m,
including in noncommutative algebras. A root near one is unique there.
This argument also works when m is divisible by the residue characteristic.
-/
namespace ACSP.LocalPower
open Filter Topology
variable (K : Type*) [NontriviallyNormedField K] [CharZero K]
    (A : Type*) [NormedRing A] [NormedAlgebra K A] [CompleteSpace A]
    {m : ℕ}

include K in
theorem power (hm : 0 < m) :
    map (fun x : A => x^m) (𝓝 1) = 𝓝 1 ∧
    ∃ U ∈ 𝓝 (1:A), Set.InjOn (fun x => x^m) U := by
  let c : Kˣ := Units.mk0 (m : K) (Nat.cast_ne_zero.mpr hm.ne')
  let L : A ≃L[K] A := c • ContinuousLinearEquiv.refl K A
  have hd : HasStrictFDerivAt (fun x : A => x^m) L.toContinuousLinearMap 1 := by
    refine (hasStrictFDerivAt_pow' (𝕜 := K) m).congr_fderiv ?_
    ext x
    change _ = (m:K) • x
    simp [Nat.cast_smul_eq_nsmul]
  let e := hd.toOpenPartialHomeomorph _
  exact ⟨by simpa using hd.map_nhds_eq_of_equiv,
    e.source, e.open_source.mem_nhds hd.mem_toOpenPartialHomeomorph_source, e.injOn⟩

variable {A}

include K in
theorem roots (hm : 0 < m) {P : A → Prop}
    (closed : ∀ᶠ y in 𝓝 (1:A), P (y^m) → P y)
    {U : Set A} (near : U ∈ 𝓝 (1:A)) :
    ∀ᶠ x in 𝓝 (1:A), P x → ∃ y ∈ U, P y ∧ y^m = x := by
  rw [← (power K A hm).1,eventually_map]
  filter_upwards [closed,near] with y hy yu py
  exact ⟨y,yu,hy py,rfl⟩

variable {B : Type*} [NormedRing B] [NormedAlgebra K B] [CompleteSpace B]

include K in
theorem equalizer {T : Type*} [Monoid T] [TopologicalSpace T]
    (hm : 0 < m) {f g : T → B} (fc : ContinuousAt f 1) (gc : ContinuousAt g 1)
    (f1 : f 1 = 1) (g1 : g 1 = 1)
    (fp : ∀ x, f (x^m) = (f x)^m) (gp : ∀ x, g (x^m) = (g x)^m) :
    ∀ᶠ y in 𝓝 (1:T), f (y^m) = g (y^m) → f y = g y := by
  obtain ⟨U,hU,inj⟩ := (power K B hm).2
  filter_upwards [fc.preimage_mem_nhds (f1.symm ▸ hU),gc.preimage_mem_nhds (g1.symm ▸ hU)]
    with y fy gy e
  exact inj fy gy ((fp _).symm.trans (e.trans (gp _)))

end ACSP.LocalPower
