import ACSP.PicardPointMaps

/-! # Families obtained from the class of the origin by two maps to the curve -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap OddCohomology
noncomputable section
variable {k G A B Y : Type} [Field k] [AddCommGroup G] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup Y] {X E : Over (Spec (CommRingCat.of k))} [GrpObj X]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
set_option maxHeartbeats 2200000
attribute [local instance] PicardProducts.c PicardProducts.a
variable [GrpObj E]
    (v : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (u : Multiplicative Y ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))

variable (P : PicardSystem X.left A) (S : PicardProducts X)
local notation "p" => (prod.fst : X ⨯ X ⟶ X)
local notation "q" => (prod.snd : X ⨯ X ⟶ X)

def slices : AddSubgroup (G → A) where
  carrier := {d | ∃ b : S.C, ∀ x : G,
    S.double.pairValue P b (𝟙 X) (toBase X ≫ v (.ofAdd x)) = d x}
  zero_mem' := ⟨0,by simp [pairValue]⟩
  add_mem' := by
    rintro d e ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,fun x => (map_add _ a b).trans (congrArg₂ (· + ·) (ha x) (hb x))⟩
  neg_mem' := by
    rintro d ⟨a,ha⟩
    exact ⟨-a,fun x => (map_neg _ a).trans (congrArg Neg.neg (ha x))⟩

variable {u} {R : PicardSystem E.left B} (O : OriginClass u R)

theorem OriginClass.from_maps (f : X ⟶ E) {d : G → Y} (h : d ∈ pointMaps v u) :
    (fun x => R.pullClass P f.left (O.delta (d x))) ∈ slices v P S := by
  obtain ⟨g,hg⟩ := h
  refine ⟨R.deviation S.double O.base (p ≫ f) (q ≫ g),fun x => ?_⟩
  have eq : f ≫ rightTranslate (u (.ofAdd (d x))) = f * (toBase X ≫ u (.ofAdd (d x))) := by
    rw [rightTranslate,comp_mul,Category.comp_id,← Category.assoc,comp_toBase]
  have pull (a b : X ⨯ X ⟶ E) (r : X ⟶ X ⨯ X) :
      S.double.pullClass P r.left (R.deviation S.double O.base a b) =
        R.deviation P O.base (r ≫ a) (r ≫ b) := by
    rw [deviation,deviation,map_sub,map_add,← R.pull_comp S.double P,← R.pull_comp S.double P,
      ← R.pull_comp S.double P,← Over.comp_left,← Over.comp_left,← Over.comp_left,comp_mul]
  dsimp only [OriginClass.delta]
  rw [pairValue,pull,← Category.assoc,prod.lift_fst,Category.id_comp,← Category.assoc,
    prod.lift_snd,Category.assoc,hg,deviation,R.constant P,add_zero,map_sub,
    ← R.pull_comp R P,← Over.comp_left,eq]

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
