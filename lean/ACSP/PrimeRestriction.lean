import ACSP.PrimeSectionProducts
import ACSP.RestrictionCocycles

/-!
# Prime levels using only ordinary external products

At level j pair sections on the first factor with the pullback
of a class on the complementary factor. The only maps involving
the ideal of the origin are restriction and passage to the limit.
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
    {H : Operators A S i} {B₁ X₀ : Type} [AddCommGroup B₁] [AddCommGroup X₀]
    {T : TateLevels F I k Z X₀} {inc : B₁ →+ X₀} {value : B₁ → Y →ₗ[k] k}
    {r : A.Δ}

/-- Restrict to the complementary factor at the origin of the first.
The map from the initial level to the limit on that factor and the
restriction map both preserve the rigidification. -/
structure FactorRestriction (r : A.Δ) (Q : V.Square)
    (E' : Evaluation k U W) (s : U →ₗ[k] U)
    (T : TateLevels F I k Z X₀) (Y : Type) [AddCommGroup Y] [Module k Y] where
  res : Pull E E' (A.middle r).toLinearMap s
  incl : Pull Q.seq E' V.onIdeal s
  prod : V.H →ₗ[k] Y →ₗ[k] (T.level 1).space
  reflect : ∀ m y, A.classes r (prod (Q.seq.π m) y).val =
    (prod (Q.seq.π (V.onIdeal m)) y).val

/-- The lifted first-factor translation acts only on sections.
The product on ordinary classes uses the pullback on the second factor. -/
structure PrimeRestriction (G : FactorRestriction (A := A) r Q E' s T Y)
    (inc : B₁ →+ X₀) (value : B₁ → Y →ₗ[k] k) (j : OddIndex) where
  Y' : Type
  [add : AddCommGroup Y']
  [mod : Module k Y']
  pull : Y →ₗ[k] Y'
  evaluate : B₁ → Y' →ₗ[k] k
  pullback : ∀ x y, evaluate x (pull y) = 0 ↔ value (j.n • x) y = 0
  prod : V.H →ₗ[k] Y' →ₗ[k] (T.level j).space
  ordinary : ∀ z y, (prod z (pull y)).val = (G.prod z y).val
  fiber : ∀ z u, G.res.classes (prod z u).val = evaluate 0 u • G.incl.classes z
  lift : ∀ x : B₁, addOrderOf x = j.n^2 →
    ∃ (g : (T.level j).T) (f : Y' ≃ₗ[k] Y'),
      (T.torsion j).label (.ofMul ((T.level j).E.q g)) = inc x ∧
      (∀ u, evaluate 0 (f u) = 0 ↔ evaluate x u = 0) ∧
      ∀ z u, (T.level j).ρ g (prod z u) = prod z (f u)

attribute [instance] PrimeRestriction.add PrimeRestriction.mod

variable [CharP k 2] [IsAlgClosed k]
    {G : FactorRestriction (A := A) H.pointAt Q E' s T Y}

theorem PrimeRestriction.translated
    (P : PrimeRestriction G inc value v.index)
    (translation : H.u = T.tower.translation)
    (a : FieldAt v →+ B₁) (ker : ∀ x, a x = 0 ↔ x ∈ ringAt v)
    (line : ∀ x, inc (a x) = T.q v (ReflectionRoot.shift i x))
    (t : v.opposites) : ∃ c : kˣ, ∀ z y,
      G.res.classes (H.u v (ReflectionRoot.shift i t.val) (G.prod z y).val) =
        (c.val * value (a t.val) y) • G.incl.classes z := by
  obtain ⟨g,f,hg,atZero,act⟩ := P.lift (t.lift a) (t.order a ker)
  obtain ⟨c,hc⟩ := t.translation T i inc a line g hg
  let m := (P.evaluate 0).comp (f.toLinearMap.comp P.pull)
  have test (y) : m y = 0 ↔ value (a t.val) y = 0 := by
    change P.evaluate 0 (f (P.pull y)) = 0 ↔ _
    rw [atZero,P.pullback,show v.index.n = v.p from rfl,t.multiple]
  obtain ⟨d,hd⟩ := equal_vanishing _ _ test
  refine ⟨c*d,fun z y => ?_⟩
  have eq : P.evaluate 0 (f (P.pull y)) = d.val * value (a t.val) y := hd y
  rw [translation,← P.ordinary,hc (P.prod z (P.pull y)),act,map_smul,P.fiber,
    eq,smul_smul,Units.val_mul,mul_assoc]

def PrimeRestriction.products
    (P : PrimeRestriction G inc value v.index)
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
