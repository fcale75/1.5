import ACSP.PicardFromTranspose
import ACSP.DualIntegralHalves

/-! # Line bundles whose two restrictions realize half an integral matrix

The subgroup of admissible numerators is defined by existence of a
bundle on the square. We only divide points by two, never line bundles. -/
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


namespace HalfFamilies
variable (v ev t embed P S)
local notation "c" x => toBase X ≫ v (Multiplicative.ofAdd x)
local notation "p" => (prod.fst : X ⨯ X ⟶ X)
local notation "q" => (prod.snd : X ⨯ X ⟶ X)

def restrictions (f : H) (b : S.C) : Prop :=
  (∀ x : G, S.double.pairValue P b (𝟙 X) (c (x+x)) = embed (ev f x)) ∧
  (∀ x : G, S.double.pairValue P b (c (x+x)) (𝟙 X) = embed (ev (t f) x))

def numerators : AddSubgroup H where
  carrier := {f | ∃ b, restrictions v ev t embed P S f b}
  zero_mem' := ⟨0,by simp [restrictions,pairValue]⟩
  add_mem' := by
    rintro f g ⟨b,hb⟩ ⟨d,hd⟩
    refine ⟨b+d,?_⟩
    unfold restrictions pairValue at hb hd ⊢
    constructor <;> intro x <;> simp only [map_add,AddMonoidHom.add_apply,hb.1,hb.2,hd.1,hd.2]
  neg_mem' := by
    rintro f ⟨b,hb⟩
    refine ⟨-b,?_⟩
    unfold restrictions pairValue at hb ⊢
    constructor <;> intro x <;> simp only [map_neg,AddMonoidHom.neg_apply,hb.1,hb.2]

local notation "N" => numerators v ev t embed P S
variable {v ev t embed P S}

theorem swap (inv : ∀ f, t (t f) = f) {f : H} (hf : f ∈ N) : t f ∈ N := by
  obtain ⟨b,l,r⟩ := hf
  refine ⟨S.double.pairValue S.double b q p,?_,?_⟩
  · intro x
    rw [pairValue,pair_pull,prod.lift_snd,prod.lift_fst,r]
  intro x
  rw [pairValue,pair_pull,prod.lift_snd,prod.lift_fst,l,inv]

def adjoint (inv : ∀ f, t (t f) = f) : (N) →+ (N) :=
  (t.comp (N).subtype).codRestrict (N) (fun a => swap inv a.property)

end HalfFamilies
end
end ACSP.Inversion.ProjectivePair.Cech
