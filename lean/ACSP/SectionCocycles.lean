import ACSP.ReflectionProduct

/-!
# Multiplying a Čech cocycle by a translated section

At the two points t = ±1/p of the first coordinate use a lift of the translated
section. If sw − w = da on the complementary factor, the reflection
changes the product by a boundary whose value at the origin is the
product of the values of a and the translated section there.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

namespace HamiltonSplit

variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] {B : QuaternionModel F D} {d : I → Fˣ}

open Inversion Kernel
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous
variable [CharZero D]

variable {k N Z : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    {E : Evaluation k N Z} {A : Inversion.Action E (B.hermitian d).group} {S : Choices B d} {i : I}


variable {Y : Type} [AddCommGroup Y] [Module k Y]
    {V : Inversion.Cover k} {v : OddPlace F}


abbrev OddPlace.opposites (v : OddPlace F) :=
  {t : FieldAt v // t = v.fraction ∨ t = -v.fraction}

structure SectionCocycles (H : Operators A S i) (V : Inversion.Cover k)
    (first : Submodule k Z) (ev : FieldAt v → Y →ₗ[k] k) where
  base : V.Z →ₗ[k] Y →ₗ[k] Z
  mul : v.opposites → V.Z →ₗ[k] Y →ₗ[k] N
  boundary : ∀ t, ∃ c : kˣ, ∀ a y,
    mul t (V.boundary a) y = E.ι (V.ev a * (c.val * ev t.val y))
  reflect : ∀ t w y, A.middle H.pointAt (mul t w y) = mul t (V.onZ w) y
  translate : ∀ t : v.opposites, ∀ w y, H.u v (ReflectionRoot.shift i t.val) (base w y) =
    E.π (mul t w y)
  integral : ∀ w y, base w y ∈ first

namespace SectionCocycles
variable {H : Operators A S i} {first : Submodule k Z} {ev : FieldAt v → Y →ₗ[k] k}
    (G : SectionCocycles H V first ev)

theorem value {w : V.Z} {a : V.C 0} (diff : V.onZ w - w = V.boundary a) (t : v.opposites) :
    ∃ c : kˣ, ∀ y, E.Value (A.middle H.pointAt).toLinearMap
      (E.π (G.mul t w y)) (V.ev a * (c.val * ev t.val y)) := by
  obtain ⟨c,h⟩ := G.boundary t
  refine ⟨c,fun y => ⟨G.mul t w y,rfl,?_⟩⟩
  rw [LinearEquiv.coe_coe,G.reflect,← LinearMap.sub_apply,← map_sub,diff,h]

theorem fixed {w : V.Z} {a : V.C 0} (diff : V.onZ w - w = V.boundary a)
    (t : v.opposites) (y : Y) : E.π (G.mul t w y) ∈ H.invariantSpace := by
  obtain ⟨c,hc⟩ := G.value diff t
  have h := (hc y).lift (A.rigid H.pointAt) (w := G.mul t w y) rfl
  rw [LinearEquiv.coe_coe] at h
  rw [H.invariant_iff,← A.over,sub_eq_iff_eq_add.mp h,map_add,E.kill,zero_add]

variable [CharP k 2]
include G in
theorem sections (Q : V.Square) :
    ∃ inc : Y →ₗ[k] H.invariantSpace, (∀ y, (inc y).val ∈ first) ∧
      ∀ t, t = v.fraction ∨ t = -v.fraction → ∃ c : kˣ, ∀ y,
        H.atOrigin (H.shiftOnInvariants v t (inc y)) = c.val * ev t y := by
  obtain ⟨x,hx,dx⟩ := V.lift_section Q.localSection Q.fixed
  let w : V.Z := ⟨x,hx⟩
  have diff : V.onZ w - w = V.boundary Q.localSection := Subtype.ext dx
  have mem (y) : G.base w y ∈ H.invariantSpace := by
    apply (H.shift_stable v v.fraction _).mp
    let t : v.opposites := ⟨v.fraction,.inl rfl⟩
    rw [G.translate t]
    exact G.fixed diff t y
  let inc := (G.base w).codRestrict H.invariantSpace mem
  refine ⟨inc,G.integral w,fun t ht => ?_⟩
  let p : v.opposites := ⟨t,ht⟩
  obtain ⟨c,h⟩ := G.value diff p
  refine ⟨c,fun y => ?_⟩
  change A.value H.pointAt.val (H.u v (ReflectionRoot.shift i t) (G.base w y)) = _
  rw [G.translate p,A.computes (h y),Q.unit,one_mul]

end SectionCocycles
end HamiltonSplit
end
end ACSP.Arithmetic
