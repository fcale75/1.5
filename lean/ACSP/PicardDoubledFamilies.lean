import ACSP.PicardHalfFamilies

/-! # Doubled polarizations suffice

The original integral matrices must give families in both directions.
For an arbitrary line bundle only its doubled polarization needs to
lie in the chosen order. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap OddCohomology
open PicardSystem
noncomputable section
variable {k A G Y H : Type} [Field k] [AddCommGroup A] [AddCommGroup G]
    [AddCommGroup Y] [AddCommGroup H]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
set_option maxHeartbeats 1500000
attribute [local instance] PicardProducts.c PicardProducts.a
variable {v : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)} {ev : H →+ (G →+ Y)}
    {t : H →+ H} {embed : Y →+ A} {P : PicardSystem X.left A} {S : PicardProducts X}


structure DoubledFamilies (v : Multiplicative G ≃* (pt ⟶ X)) (ev : H →+ (G →+ Y))
    (t : H →+ H) (embed : Y →+ A) (P : PicardSystem X.left A) (S : PicardProducts X) where
  inj : Function.Injective embed
  polar : ∀ a : A, ∃ f : H, t f = f ∧ ∀ x : G,
    P.pullClass P (rightTranslate (v (.ofAdd (x+x)))).left a - a = embed (ev f x)
  family : ∀ f : H, ∃ b : S.C,
    (∀ x : G, S.double.pairValue P b (𝟙 X) (toBase X ≫ v (.ofAdd x)) = embed (ev f x)) ∧
    (∀ x : G, S.double.pairValue P b (toBase X ≫ v (.ofAdd x)) (𝟙 X) = embed (ev (t f) x))

namespace DoubledFamilies
open HalfFamilies
variable (D : DoubledFamilies v ev t embed P S)
local notation "N" => numerators v ev t embed P S
local notation "p" => (prod.fst : X ⨯ X ⟶ X)
local notation "q" => (prod.snd : X ⨯ X ⟶ X)

include D in
theorem twice (f : H) : f+f ∈ N := by
  obtain ⟨b,l,r⟩ := D.family f
  exact ⟨b,fun x => by rw [l,map_add ev,AddMonoidHom.add_apply,map_add (ev f)],
    fun x => by rw [r,map_add t,map_add ev,AddMonoidHom.add_apply,map_add (ev (t f))]⟩

variable [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]

include D in
theorem polarization (a : A) : ∃ f : N, ∀ x : G,
    P.pullClass P (rightTranslate (v (.ofAdd (x+x)))).left a - a = embed (ev f.val x) := by
  obtain ⟨f,sym,eq⟩ := D.polar a
  suffices mem : f ∈ N from ⟨⟨f,mem⟩,eq⟩
  have := SquareZero.comm_of_points v
  refine ⟨P.deviation S.double a p q,?_,?_⟩
  · intro x
    rw [pairValue,P.pull_deviation,deviation,P.constant P,
      show P.pullClass P (Over.Hom.left (𝟙 X)) a = a from P.pull_id a,add_zero]
    exact eq x
  intro x
  rw [pairValue,P.pull_deviation,deviation,P.constant P,
    show P.pullClass P (Over.Hom.left (𝟙 X)) a = a from P.pull_id a,zero_add,sym,
    mul_comm _ (𝟙 X)]
  exact eq x

open Arithmetic.HamiltonSplit HalfFamilies
variable (half : G →+ G) (law : ∀ x, half x + half x = x)
    (inv : ∀ f, t (t f) = f)

def complete (D : DoubledFamilies v ev t embed P S)
    (law : ∀ x, half x + half x = x) (inv : ∀ f, t (t f) = f) :
    DualFamilies v
      (AddMonoidHom.mk' (fun f : N => (ev f.val).comp half)
        (fun f g => AddMonoidHom.ext fun x => by
          change ev (f.val+g.val) (half x) = ev f.val (half x) + ev g.val (half x)
          rw [map_add,AddMonoidHom.add_apply]))
      (HalfFamilies.adjoint (v := v) (P := P) (S := S) (embed := embed) (ev := ev) inv) embed P S where
  inj := D.inj
  polar a := by
    obtain ⟨f,h⟩ := D.polarization a
    refine ⟨f,fun x => ?_⟩
    have e := h (half x)
    rw [law] at e
    exact e
  family f := f.property.choose
  first f x := by
    have h := f.property.choose_spec.1 (half x)
    rw [law] at h
    exact h
  second f x := by
    have h := f.property.choose_spec.2 (half x)
    rw [law] at h
    exact h

end DoubledFamilies
end
end ACSP.Inversion.ProjectivePair.Cech
