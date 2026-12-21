import ACSP.SectionPoints
import ACSP.HamiltonIsometries

/-!
# Evaluation on a product of two factors

The first factor supplies sections. The complementary factor supplies
the inversion class. Restriction to the latter factor is evaluation of
the section at zero. This works in the direct limit as well, so the
pullbacks need not be indexed by a particular finite level.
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
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => FiniteIsometries.groups B d

open Inversion Kernel
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous
variable [CharZero D]
local notation "ρ" => FiniteIsometries.diagonal B d

variable {k N Z : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    {E : Evaluation k N Z} {A : Inversion.Action E (B.hermitian d).group} {S : Choices B d} {i : I}


variable {U Y X M W : Type} [AddCommGroup U] [Module k U] [AddCommGroup Y] [Module k Y]
    [AddCommGroup X] [AddCommGroup M] [Module k M] [AddCommGroup W] [Module k W]
    {V : Inversion.Cover k} {Q : V.Square} {v : OddPlace F} {D₁ : Sections (k := k) v X Y U}
    {H : Operators A S i} {E' : Evaluation k M W} {t : M →ₗ[k] M}

structure ExternalProduct (H : Operators A S i) (D₁ : Sections (k := k) v X Y U)
    (Q : V.Square) (E' : Evaluation k M W) (t : M →ₗ[k] M)
    (first : Submodule k Z := H.initial) where
  prod : V.H →ₗ[k] U →ₗ[k] Z
  restriction : Pull E E' (A.middle H.pointAt).toLinearMap t
  inclusion : Pull Q.seq E' V.onIdeal t
  rigid : ∀ c, t (E'.ι c) = E'.ι c
  fiber : ∀ z u, restriction.classes (prod z u) = D₁.zero u • inclusion.classes z
  reflect : ∀ m u, A.classes H.pointAt (prod (Q.seq.π m) u) = prod (Q.seq.π (V.onIdeal m)) u
  translate : ∀ a z u, H.u v (ReflectionRoot.shift i a) (prod z u) = prod z (D₁.shift a u)
  integral : ∀ z y, prod z (D₁.inc y) ∈ first

namespace ExternalProduct
variable {first : Submodule k Z} (G : ExternalProduct H D₁ Q E' t first)

def base (z : V.H) (y : Y) := G.prod z (D₁.inc y)

theorem invariant {z : V.H} (e : Q.seq.Value V.onIdeal z 1) (u : U) :
    A.classes H.pointAt (G.prod z u) = G.prod z u := by
  obtain ⟨m,rfl,h⟩ := e
  rw [G.reflect,sub_eq_iff_eq_add.mp h,map_add,Q.seq.kill,zero_add]

def term (z : V.H) (a : FieldAt v) : Y →ₗ[k] Z :=
  (G.prod z).comp ((D₁.shift a).toLinearMap.comp D₁.inc)

def translates (z : V.H) (e : Q.seq.Value V.onIdeal z 1) :
    Translates E (A.middle H.pointAt).toLinearMap E' t Y Q z where
  five := G.inclusion
  includeFactor := G.restriction
  rigid := G.rigid
  atP := D₁.eval v.fraction
  atNegP := D₁.eval (-v.fraction)
  separate := D₁.opposite
  plus := G.term z v.fraction
  minus := G.term z (-v.fraction)
  c := 1
  d := 1
  positive y := by rw [Units.val_one,one_mul]; exact G.fiber _ _
  negative y := by rw [Units.val_one,one_mul]; exact G.fiber _ _
  fixed y w hw := by
    rw [LinearEquiv.coe_coe,A.over,hw,map_add]
    exact congrArg₂ (· + ·) (G.invariant e _) (G.invariant e _)

theorem plus (z : V.H) (e : Q.seq.Value V.onIdeal z 1) (y : Y) :
    H.u v (ReflectionRoot.shift i v.fraction) (G.base z y) = (G.translates z e).plus y :=
  G.translate _ _ _

theorem minus (z : V.H) (e : Q.seq.Value V.onIdeal z 1) (y : Y) :
    H.u v (-(ReflectionRoot.shift i v.fraction)) (G.base z y) = (G.translates z e).minus y := by
  have neg : -ReflectionRoot.shift i v.fraction = ReflectionRoot.shift i (-v.fraction) := by
    funext j
    rcases j with j|j
    · exact neg_zero
    by_cases h : j = i <;> simp [ReflectionRoot.shift,h]
  rw [neg]
  exact G.translate _ _ _


/-- The evaluation at the reflection is the sum of the evaluations
at zero of the two translated sections. -/
theorem value (z : V.H) (e : Q.seq.Value V.onIdeal z 1) (y : Y) :
    E.Value (A.middle H.pointAt).toLinearMap
      (H.u v (ReflectionRoot.shift i v.fraction) (G.base z y) +
       H.u v (-(ReflectionRoot.shift i v.fraction)) (G.base z y))
      (D₁.eval v.fraction y + D₁.eval (-v.fraction) y) := by
  rw [G.plus z e,G.minus z e]
  let T := G.translates z e
  apply Evaluation.Value.of_pullback G.restriction.middle G.restriction.classes
    G.restriction.base G.restriction.comm G.restriction.over G.rigid (T.fixed y)
  have h (a : FieldAt v) :
      E'.Value t (G.restriction.classes (G.term z a y)) (D₁.eval a y) := by
    change E'.Value t (G.restriction.classes (G.prod z (D₁.shift a (D₁.inc y)))) (D₁.zero (D₁.shift a (D₁.inc y)))
    rw [G.fiber]
    simpa only [mul_one] using (e.pullback G.inclusion.middle G.inclusion.classes
      G.inclusion.base G.inclusion.comm G.inclusion.over).smul (D₁.zero (D₁.shift a (D₁.inc y)))
  rw [map_add]
  exact (h v.fraction).add (h (-v.fraction))

theorem detects [CharP k 2] :
    ∃ z y, Q.seq.Value V.onIdeal z 1 ∧ D₁.eval (-v.fraction) y = 0 ∧
      D₁.eval v.fraction y ≠ 0 ∧
      A.value H.pointAt.val
        (H.u v (ReflectionRoot.shift i v.fraction) (G.base z y) +
         H.u v (-(ReflectionRoot.shift i v.fraction)) (G.base z y)) ≠ 0 := by
  obtain ⟨z,e,_⟩ := Q.witness
  obtain ⟨y,hy,hp⟩ := Set.not_subset.mp D₁.opposite
  have hn : D₁.eval (-v.fraction) y = 0 := hy
  refine ⟨z,y,e,hn,hp,?_⟩
  rw [A.computes (G.value z e y),hn,add_zero]
  exact hp

end ExternalProduct
end HamiltonSplit
end
end ACSP.Arithmetic
