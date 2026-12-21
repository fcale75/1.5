import ACSP.BundleProducts
import ACSP.InversionNorm
import ACSP.EvaluationPullback

/-! # Inversion on the evaluation sequence from ordinary external products -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

namespace HamiltonSplit

variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] {B : QuaternionModel F D} {d : I → Fˣ}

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


open LocalFunctions
variable {B₂ P : Type} [AddCommGroup B₂] [AddCommGroup P]
    {φ : B₁ →+ B₂}


namespace FactorRestriction
variable {D₁ : FirstBundle k B₁} (G : FactorRestriction (A := A) r Q E' s T D₁.Y)
    (g : A.Δ)

/-- Naturality of restriction along {0} × X and interchange of the two
sections of the first factor under simultaneous inversion. -/
structure InversionLaws : Prop where
  restrict : ∀ w, G.res.middle (A.middle g w) = s (G.res.middle w)
  exchange : ∀ m u v, A.classes g (G.prod (Q.seq.π m) (D₁.pair u v)).val =
    (G.prod (Q.seq.π (V.onIdeal m)) (D₁.pair v u)).val

variable {G g}

theorem split_inversion (laws : G.InversionLaws g)
    {j : OddIndex} (layer : BundleProducts D₁ G inc j)
    (free : ∃ u : D₁.Half, u.val 0 ≠ 0) :
    ∃ f : Pull Q.seq E V.onIdeal (A.middle g).toLinearMap,
      ∀ z, f.classes z ∈ (T.level 1).space := by
  obtain ⟨u,hu⟩ := free
  obtain ⟨v,hv,flip⟩ := D₁.norm_normalized u hu
  let y := D₁.pair u v
  let f := (T.level 1).space.subtype.comp (G.prod.flip y)
  have fiber (z) : G.res.classes (f z) = G.incl.classes z := by
    change G.res.classes (G.prod z y).val = _
    rw [← layer.ordinary,layer.fiber]
    change y.val (j.n • (0 : B₁)) • _ = _
    rw [smul_zero,show y.val 0 = 1 from hv,one_smul]
  let l := G.res.glue.comp ((f.comp Q.seq.π).prod G.incl.middle)
  have over (m) : E.π (l m) = f (Q.seq.π m) := G.res.glue_class _ _
  have res (m) : G.res.middle (l m) = G.incl.middle m :=
    G.res.glue_restrict ((G.incl.over m).trans (fiber _).symm)
  refine ⟨⟨l,f,?_,?_,over⟩,fun z => (G.prod z y).property⟩
  · intro a
    apply G.res.ext_middle
    · rw [over,Q.seq.kill,map_zero,E.kill]
    · rw [res,G.incl.base,G.res.base]
  · intro m
    change l (V.onIdeal m) = A.middle g (l m)
    apply G.res.ext_middle
    · rw [over,A.over,over]
      have h := laws.exchange m u v
      rw [flip] at h
      exact h.symm
    · rw [res,laws.restrict,res,G.incl.comm]

end FactorRestriction
end HamiltonSplit
end
end ACSP.Arithmetic
