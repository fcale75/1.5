import ACSP.FactorTensor
import ACSP.FrameScalars

/-! # Inversion from the initial product alone

Tensoring with one nonzero class on the complement embeds the sections
of the first factor into the initial cohomology space. Hence these
sections form a finite dimensional space. This suffices for uniqueness
of the lift of inversion up to a scalar. -/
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



open TensorProduct

theorem FactorTensor.finite_first [CharP k 2] {D₁ : FirstBundle k B₁} {g : A.Δ}
    (B₀ : FactorTensor D₁ (A := A) r g Q E' s T)
    [FiniteDimensional k (T.level 1).space] : FiniteDimensional k D₁.Y := by
  have := Q.ordinary_nontrivial
  obtain ⟨z,hz⟩ := exists_ne (0 : V.H)
  apply FiniteDimensional.of_injective
    (B₀.e.toLinearMap.comp ((TensorProduct.mk k D₁.Y V.H).flip z))
  intro u v huv
  change B₀.e (u ⊗ₜ[k] z) = B₀.e (v ⊗ₜ[k] z) at huv
  refine Subtype.ext (funext (fun x => smul_left_injective k hz ?_))
  dsimp only
  rw [← D₁.fibers_product B₀.e u z x,← D₁.fibers_product B₀.e v z x,huv]

namespace FactorRestriction
variable {D₁ : FirstBundle k B₁} (G : FactorRestriction (A := A) r Q E' s T D₁.Y)
    (g : A.Δ)



variable {G g}

theorem split_origin (laws : G.InversionLaws g)
    (fiber₀ : ∀ z (y : D₁.Y), G.res.classes (G.prod z y).val = y.val 0 • G.incl.classes z)
    (free : ∃ u : D₁.Half, u.val 0 ≠ 0) :
    ∃ f : Pull Q.seq E V.onIdeal (A.middle g).toLinearMap,
      ∀ z, f.classes z ∈ (T.level 1).space := by
  obtain ⟨u,hu⟩ := free
  obtain ⟨v,hv,flip⟩ := D₁.norm_normalized u hu
  let y := D₁.pair u v
  let f := (T.level 1).space.subtype.comp (G.prod.flip y)
  have fiber (z) : G.res.classes (f z) = G.incl.classes z := by
    change G.res.classes (G.prod z y).val = _
    rw [fiber₀,show y.val 0 = 1 from hv,one_smul]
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


variable [CharP k 2] [IsAlgClosed k] [FiniteDimensional k D₁.Y]
    (free : ∃ u : D₁.Half, u.val 0 ≠ 0)
include free

theorem FirstInversion.interchange_initial (act : G.FirstInversion g)
    (twice : g * g = 1)
    (z : V.H) (u v : D₁.Half) :
    A.classes g (G.prod z (D₁.pair u v)).val = (G.prod z (D₁.pair v u)).val := by
  obtain ⟨_,c,h,action⟩ := act
  obtain ⟨t,ht⟩ := free
  obtain ⟨w,hw,_⟩ := D₁.norm_normalized t ht
  obtain ⟨a,ha⟩ := RegularChange.proportional (D₁.pair t w)
    ⟨0,hw.trans_ne one_ne_zero⟩ D₁.interchange_regular h
  have lift (y : D₁.Y) : D₁.liftNegative h y = a.val • D₁.liftNegative D₁.interchange_regular y := by
    refine Subtype.ext (funext (fun x => ?_))
    change (c x).val * y.val (-x) = a.val * ((D₁.interchangeScale x).val * y.val (-x))
    rw [ha,Units.val_mul,mul_assoc]
  have flip (x y : D₁.Half) :
      A.classes g (G.prod z (D₁.pair x y)).val = a.val • (G.prod z (D₁.pair y x)).val := by
    rw [action,lift,D₁.interchange_pair,map_smul]
    rfl
  rw [flip]
  by_cases zero : (G.prod z (D₁.pair v u)).val = 0
  · rw [zero,smul_zero]
  have e : a.val ^ 2 = 1 := by
    apply smul_left_injective k zero
    dsimp only
    rw [pow_two,mul_smul,← flip u v,← map_smul,← flip v u,one_smul]
    change (A.classes g * A.classes g) _ = _
    rw [← map_mul,twice,map_one]
    rfl
  have one : a.val = 1 := (sq_eq_one_iff.mp e).elim id (fun h => h.trans (CharTwo.neg_eq _))
  rw [one,one_smul]

theorem FirstInversion.simultaneous_initial (act : G.FirstInversion (r⁻¹ * g))
    (square : (r⁻¹ * g) * (r⁻¹ * g) = 1) : G.InversionLaws g := by
  have prod : A.middle g = A.middle r * A.middle (r⁻¹ * g) := by
    rw [← map_mul,mul_inv_cancel_left]
  have prod' : A.classes g = A.classes r * A.classes (r⁻¹ * g) := by
    rw [← map_mul,mul_inv_cancel_left]
  constructor
  · intro w
    rw [prod]
    change G.res.middle ((A.middle r).toLinearMap (A.middle (r⁻¹ * g) w)) = _
    rw [G.res.comm,act.1]
  intro m u v
  rw [prod']
  change A.classes r (A.classes (r⁻¹ * g) _) = _
  rw [act.interchange_initial free square,G.reflect]

theorem FirstInversion.laws_initial [CharZero D] [DecidableEq I]
    (act : G.FirstInversion (r⁻¹ * g)) (hr : r.val = B.pointAt d i) (hg : g.val = inversion B d) :
    G.InversionLaws g := by
  apply act.simultaneous_initial free
  have ri : r⁻¹ = r := Subtype.ext (by rw [Subgroup.coe_inv,hr,point_inv])
  have gi : g⁻¹ = g := by
    apply Subtype.ext
    rw [Subgroup.coe_inv,hg]
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    rfl
  have cr : Commute r g := Subtype.ext (by
    rw [Subgroup.coe_mul,Subgroup.coe_mul,hg]
    exact inversion_central _)
  rw [ri,mul_assoc,← mul_assoc g,← cr.eq,mul_assoc,show g*g = 1 by simpa only [gi] using inv_mul_cancel g,
    mul_one]
  simpa only [ri] using inv_mul_cancel r

end FactorRestriction
end HamiltonSplit
end
end ACSP.Arithmetic

