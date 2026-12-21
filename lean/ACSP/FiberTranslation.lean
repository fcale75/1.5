import ACSP.PrimeFactorSections
import ACSP.PrimeRestriction

/-! # Restriction of translates to a fiber

Only the initial products and a set containing their translates enter. A lift of a
translation identifies the two fibers up to a nonzero scalar independent
of the class. This condition propagates from generators to all torsion. -/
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


variable {k N Z : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    {E : Evaluation k N Z} {A : Inversion.Action E (B.hermitian d).group} {S : Choices B d} {i : I}


variable {Y : Type} [AddCommGroup Y] [Module k Y]
    {V : Inversion.Cover k} {v : OddPlace F}



variable {U W : Type} [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
    {E' : Evaluation k U W} {s : U →ₗ[k] U} {Q : V.Square}
    {B₁ X₀ : Type} [AddCommGroup B₁] [AddCommGroup X₀]
    {T : TateLevels F I k Z X₀} {inc : B₁ →+ X₀} {value : B₁ → Y →ₗ[k] k}
    {r : A.Δ}


structure FiberTranslation (G : FactorRestriction (A := A) r Q E' s T Y)
    (inc : B₁ →+ X₀) (value : B₁ → Y →ₗ[k] k) (j : OddIndex) where
  res : (T.level j).space →ₗ[k] (B₁ → W)
  domain : Set (T.level j).space
  initial : ∀ z y, includeOne T j (G.prod z y) ∈ domain
  origin : ∀ u ∈ domain, res u 0 = G.res.classes u.val
  pull : ∀ z y x, res (includeOne T j (G.prod z y)) x = value (j.n • x) y • G.incl.classes z
  points : Set B₁
  span : ∀ x, j.n^2 • x = 0 → x ∈ AddSubgroup.closure points
  shift : ∀ a ∈ points, ∃ g : (T.level j).T,
    (T.torsion j).label (.ofMul ((T.level j).E.q g)) = inc a ∧
    (∀ u, (T.level j).ρ g u ∈ domain ↔ u ∈ domain) ∧
    ∀ x, ∃ b : kˣ, ∀ u ∈ domain, res ((T.level j).ρ g u) x = b.val • res u (x+a)

section
omit [DecidableEq I]
variable {j : OddIndex} {G : FactorRestriction (A := A) r Q E' s T Y}

theorem FiberTranslation.at_zero (P : FiberTranslation G inc value j) (z y) :
    G.res.classes (G.prod z y).val = value 0 y • G.incl.classes z := by
  have e := P.pull z y 0
  rw [P.origin _ (P.initial z y),smul_zero] at e
  exact e

theorem FiberTranslation.shifts (P : FiberTranslation G inc value j)
    (a : B₁) (ha : j.n^2 • a = 0) :
    ∃ g : (T.level j).T, (T.torsion j).label (.ofMul ((T.level j).E.q g)) = inc a ∧
    (∀ u, (T.level j).ρ g u ∈ P.domain ↔ u ∈ P.domain) ∧
    ∀ x, ∃ b : kˣ, ∀ u ∈ P.domain, P.res ((T.level j).ρ g u) x = b.val • P.res u (x+a) := by
  have mem := P.span a ha
  clear ha
  induction mem using AddSubgroup.closure_induction with
  | mem x hx => exact P.shift x hx
  | zero =>
    refine ⟨1,?_,fun u => by rw [map_one]; rfl,fun x => ⟨1,fun u _ => ?_⟩⟩
    · rw [map_one,show Additive.ofMul (1 : (T.level j).K) = 0 from rfl,map_zero,map_zero]
    · rw [map_one,add_zero,Units.val_one,one_smul]
      rfl
  | add a b _ _ left right =>
    obtain ⟨g,hg,stable,act⟩ := left
    obtain ⟨f,hf,stable',act'⟩ := right
    refine ⟨g*f,?_,?_,fun x => ?_⟩
    · rw [map_mul]
      change (T.torsion j).label (.ofMul ((T.level j).E.q g) + .ofMul ((T.level j).E.q f)) = _
      rw [map_add,hg,hf,map_add]
    · intro u
      rw [map_mul,LinearEquiv.mul_apply,stable,stable']
    obtain ⟨c,hc⟩ := act x
    obtain ⟨d,hd⟩ := act' (x+a)
    exact ⟨c*d,fun u hu => by
      rw [map_mul,LinearEquiv.mul_apply,hc _ ((stable' u).mpr hu),hd _ hu,smul_smul,
        Units.val_mul,add_assoc]⟩
  | neg a _ ih =>
    obtain ⟨g,hg,stable,act⟩ := ih
    have back (u) : (T.level j).ρ g⁻¹ u ∈ P.domain ↔ u ∈ P.domain := by
      rw [← stable ((T.level j).ρ g⁻¹ u),← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one]
      rfl
    refine ⟨g⁻¹,?_,back,fun x => ?_⟩
    · rw [map_inv]
      change (T.torsion j).label (-Additive.ofMul ((T.level j).E.q g)) = _
      rw [map_neg,hg,map_neg]
    obtain ⟨b,hb⟩ := act (x + -a)
    refine ⟨b⁻¹,fun u hu => ?_⟩
    have eq := hb ((T.level j).ρ g⁻¹ u) ((back u).mpr hu)
    rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one,neg_add_cancel_right] at eq
    change P.res u (x + -a) = _ at eq
    rw [eq,smul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]

end

variable [CharZero D] [CharP k 2] [IsAlgClosed k] {H : Operators A S i}
    {G : FactorRestriction (A := A) H.pointAt Q E' s T Y}

theorem FiberTranslation.translated
    (P : FiberTranslation G inc value v.index)
    (translation : H.u = T.tower.translation)
    (a : FieldAt v →+ B₁) (ker : ∀ x, a x = 0 ↔ x ∈ ringAt v)
    (line : ∀ x, inc (a x) = T.q v (ReflectionRoot.shift i x))
    (t : v.opposites) : ∃ c : kˣ, ∀ z y,
      G.res.classes (H.u v (ReflectionRoot.shift i t.val) (G.prod z y).val) =
        (c.val * value (a t.val) y) • G.incl.classes z := by
  have hx : v.index.n^2 • t.lift a = 0 := by
    rw [show v.index.n = v.p from rfl,← t.order a ker,addOrderOf_nsmul_eq_zero]
  obtain ⟨g,hg,stable,act⟩ := P.shifts (t.lift a) hx
  obtain ⟨c,hc⟩ := t.translation T i inc a line g hg
  obtain ⟨d,hd⟩ := act 0
  refine ⟨c*d,fun z y => ?_⟩
  change G.res.classes (H.u v (ReflectionRoot.shift i t.val)
    (includeOne T v.index (G.prod z y)).val) = _
  rw [translation,hc (includeOne T v.index (G.prod z y)),map_smul,
    ← P.origin _ ((stable _).mpr (P.initial z y)),hd _ (P.initial z y),zero_add,
    P.pull,show v.index.n = v.p from rfl,t.multiple,smul_smul,smul_smul,Units.val_mul,mul_assoc]

def FiberTranslation.products
    (P : FiberTranslation G inc value v.index)
    (translation : H.u = T.tower.translation)
    (a : FieldAt v →+ B₁) (ker : ∀ x, a x = 0 ↔ x ∈ ringAt v)
    (line : ∀ x, inc (a x) = T.q v (ReflectionRoot.shift i x)) :
    RestrictionProducts (v := v) H Q E' s (T.level 1).space (fun t => value (a t)) where
  res := G.res
  inc := G.incl
  prod := G.prod
  reflect := G.reflect
  fiber := P.translated translation a ker line

end HamiltonSplit
end
end ACSP.Arithmetic


