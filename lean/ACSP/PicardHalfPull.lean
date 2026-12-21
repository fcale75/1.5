import ACSP.PicardHalfFamilies

/-! # Pulling a family back by the same endomorphism on both factors -/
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
local notation "N" => numerators v ev t embed P S
local notation "p" => (prod.fst : X ⨯ X ⟶ X)
local notation "q" => (prod.snd : X ⨯ X ⟶ X)
variable (g : X ⟶ X) (u : G →+ G) (d : Y →+ Y) (m : H →+ H)
    (act : ∀ x, v (.ofAdd x) ≫ g = v (.ofAdd (u x)))
    (dual : ∀ y, P.pullClass P g.left (embed y) = embed (d y))
    (formula : ∀ f x, ev (m f) x = d (ev f (u x)))
    (comm : ∀ f, m (t f) = t (m f))

include act dual formula comm in
theorem pull_mem {f : H} (hf : f ∈ N) : m f ∈ N := by
  obtain ⟨b,l,r⟩ := hf
  refine ⟨S.double.pairValue S.double b (p ≫ g) (q ≫ g),?_,?_⟩
  · intro x
    have h := S.double.pair_pull P b P (𝟙 X) (toBase X ≫ v (.ofAdd (u x+u x))) g
    rw [l,dual,Category.comp_id,← Category.assoc,comp_toBase] at h
    rw [pairValue,pair_pull,← Category.assoc,prod.lift_fst,← Category.assoc,prod.lift_snd,
      Category.assoc,act,map_add,Category.id_comp,formula]
    exact h.symm
  intro x
  have h := S.double.pair_pull P b P (toBase X ≫ v (.ofAdd (u x+u x))) (𝟙 X) g
  rw [r,dual,Category.comp_id,← Category.assoc,comp_toBase] at h
  rw [pairValue,pair_pull,← Category.assoc,prod.lift_fst,← Category.assoc,prod.lift_snd,
    Category.assoc,act,map_add,Category.id_comp,← comm,formula]
  exact h.symm

end HalfFamilies
end
end ACSP.Inversion.ProjectivePair.Cech
