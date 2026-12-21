import ACSP.SectionCocycles
import ACSP.EvaluationPullback

/-!
# Recovering products on ideal cohomology by restriction

A translated ordinary product restricts to a scalar multiple of
the complementary class. Lift this multiple on the complementary
factor and use the Cartesian square to recover the product lift.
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



variable {U W : Type} [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
    {E' : Evaluation k U W} {s : U →ₗ[k] U} {Q : V.Square}
    {H : Operators A S i} {first : Submodule k Z} {ev : FieldAt v → Y →ₗ[k] k}

structure RestrictionProducts (H : Operators A S i) (Q : V.Square)
    (E' : Evaluation k U W) (s : U →ₗ[k] U)
    (first : Submodule k Z) (ev : FieldAt v → Y →ₗ[k] k) where
  res : Pull E E' (A.middle H.pointAt).toLinearMap s
  inc : Pull Q.seq E' V.onIdeal s
  prod : V.H →ₗ[k] Y →ₗ[k] first
  reflect : ∀ m y, A.classes H.pointAt (prod (Q.seq.π m) y).val =
    (prod (Q.seq.π (V.onIdeal m)) y).val
  fiber : ∀ t : v.opposites, ∃ c : kˣ, ∀ z y,
    res.classes (H.u v (ReflectionRoot.shift i t.val) (prod z y).val) =
      (c.val * ev t.val y) • inc.classes z

namespace RestrictionProducts
variable (G : RestrictionProducts H Q E' s first ev)

def base : V.Z →ₗ[k] Y →ₗ[k] Z :=
  (LinearMap.llcomp k Y _ _ first.subtype).comp (G.prod.comp V.boundary.range.mkQ)

def ordinary (t : v.opposites) : V.Z →ₗ[k] Y →ₗ[k] Z :=
  (LinearMap.llcomp k Y _ _ (H.u v (ReflectionRoot.shift i t.val)).toLinearMap).comp G.base

def restricted (t : v.opposites) : V.Z →ₗ[k] Y →ₗ[k] U :=
  (((G.fiber t).choose.val • ev t.val).smulRight
    (G.inc.middle.comp V.B₀.mkQ)).flip

theorem compatible (t : v.opposites) (z : V.Z) (y : Y) :
    E'.π (G.restricted t z y) = G.res.classes (G.ordinary t z y) := by
  change E'.π (((G.fiber t).choose.val * ev t.val y) • G.inc.middle (V.B₀.mkQ z)) = _
  rw [map_smul,G.inc.over]
  exact ((G.fiber t).choose_spec (V.boundary.range.mkQ z) y).symm

def product (t : v.opposites) : V.Z →ₗ[k] Y →ₗ[k] N :=
  LinearMap.mk₂ k (fun z y => G.res.glue (G.ordinary t z y,G.restricted t z y))
    (by intros; rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,← Prod.mk_add_mk, map_add])
    (by intros; rw [map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,← Prod.smul_mk, map_smul])
    (by intros; rw [map_add,map_add,← Prod.mk_add_mk, map_add])
    (by intros; rw [map_smul,map_smul,← Prod.smul_mk, map_smul])

theorem project (t : v.opposites) (z : V.Z) (y : Y) :
    E.π (G.product t z y) = G.ordinary t z y := G.res.glue_class _ _

theorem restrict_product (t : v.opposites) (z : V.Z) (y : Y) :
    G.res.middle (G.product t z y) =
      ((G.fiber t).choose.val * ev t.val y) • G.inc.middle (V.B₀.mkQ z) :=
  G.res.glue_restrict (G.compatible t z y)

theorem on_boundary (t : v.opposites) (a : V.C 0) (y : Y) :
    G.product t (V.boundary a) y =
      E.ι (V.ev a * ((G.fiber t).choose.val * ev t.val y)) := by
  apply G.res.ext_middle
  · rw [G.project,E.kill]
    have h : V.boundary.range.mkQ (V.boundary a) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (V.boundary.mem_range_self a)
    change H.u v (ReflectionRoot.shift i t.val)
      (G.prod (V.boundary.range.mkQ (V.boundary a)) y).val = 0
    rw [h,map_zero,LinearMap.zero_apply,Submodule.coe_zero,map_zero]
  · rw [G.restrict_product,G.res.base,← V.constant_boundary Q.localSection Q.unit a]
    change _ • G.inc.middle (Q.seq.ι (V.ev a)) = _
    rw [G.inc.base,← map_smul,smul_eq_mul,mul_comm]

theorem reflected (t : v.opposites) (z : V.Z) (y : Y) :
    A.middle H.pointAt (G.product t z y) = G.product t (V.onZ z) y := by
  apply G.res.ext_middle
  · rw [A.over,G.project,G.project]
    change A.classes H.pointAt (H.u v (ReflectionRoot.shift i t.val)
      (G.prod (Q.seq.π (V.B₀.mkQ z)) y).val) =
      H.u v (ReflectionRoot.shift i t.val) (G.prod (Q.seq.π (V.onIdeal (V.B₀.mkQ z))) y).val
    rw [H.cov,G.reflect]
    change H.u v (Sp.act ((S.place v).factor.proj (reflection B d i))
      (ReflectionRoot.shift i t.val)) _ = _
    rw [shift_fixed]
  · change G.res.middle ((A.middle H.pointAt).toLinearMap _) = _
    rw [G.res.comm,G.restrict_product,G.restrict_product,map_smul,← G.inc.comm]
    rfl

def cocycles : SectionCocycles H V first ev where
  base := G.base
  mul := G.product
  boundary t := ⟨_,G.on_boundary t⟩
  reflect := G.reflected
  translate t z y := (G.project t z y).symm
  integral z y := (G.prod (V.boundary.range.mkQ z) y).property

end RestrictionProducts
end HamiltonSplit
end
end ACSP.Arithmetic
