import ACSP.DeckSectionUnique

/-! # The character of the group of covering transformations -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {f y : X ⟶ X} {L P M : X.Modules} {U V : X.Opens}
namespace DeckValue
set_option maxHeartbeats 1400000

variable {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    {z : Spec (CommRingCat.of k) ⟶ X} (rat : z ≫ p = 𝟙 _)
    (over : f ≫ p = p) [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p]
    (line : locallyFreeOne P) (s : Sections p (directImage P f) ⊤)
    (fr : LocalFrameMap.FrameOn ((pullback f).obj P) (f ⁻¹ᵁ ⊤) s)
    {G : Type} [Group G] (D : Motions p G) (fixes : ∀ g, D.move g ≫ f = f)

omit [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p] in
include line fixes in
theorem compose (x y : G) :
    deckAct (fixes y) P ≫ deckAct (fixes x) P = deckAct (fixes (x*y)) P := by
  rw [deck_comp line]
  simp only [D.mul]

def coefficient (g : G) : k :=
  (span rat over s fr (onSections p (deckAct (fixes g) P) ⊤ s)).choose

theorem coefficient_eq (g : G) :
    onSections p (deckAct (fixes g) P) ⊤ s = coefficient rat over s fr D fixes g • s :=
  (span rat over s fr (onSections p (deckAct (fixes g) P) ⊤ s)).choose_spec

def scalarHom (line' : locallyFreeOne P) : G →* k where
  toFun := coefficient rat over s fr D fixes
  map_one' := by
    have h : deckAct (fixes 1) P = 𝟙 _ := by
      simp only [D.one]
      exact deck_id line'
    apply smul_left_injective k (nonzero s fr z rat)
    dsimp only
    rw [← coefficient_eq,h,one_smul]
    rfl
  map_mul' x y := by
    apply smul_left_injective k (nonzero s fr z rat)
    dsimp only
    rw [← coefficient_eq,← compose line' D fixes]
    change onSections p (deckAct (fixes x) P) ⊤
      (onSections p (deckAct (fixes y) P) ⊤ s) = _
    rw [coefficient_eq rat over s fr D fixes y,_root_.map_smul,
      coefficient_eq rat over s fr D fixes x,smul_comm,mul_smul]

def character : G →* kˣ :=
  (scalarHom rat over s fr D fixes line).toHomUnits

theorem character_value (g : G) :
    onLine p f P (fixes g) (character rat over line s fr D fixes g) :=
  ⟨s,fr,coefficient_eq rat over s fr D fixes g⟩

theorem character_iff (g : G) (a : kˣ) :
    onLine p f P (fixes g) a ↔ a = character rat over line s fr D fixes g :=
  ⟨fun h => h.unique rat over (character_value rat over line s fr D fixes g),
   fun h => h.symm ▸ character_value rat over line s fr D fixes g⟩

end DeckValue
end
end ACSP.Inversion.ProjectivePair.Cech
