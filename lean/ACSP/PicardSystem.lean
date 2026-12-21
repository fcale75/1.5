import ACSP.CoordinateTranslate
import ACSP.DeckTensorCharacter

/-! # Invertible sheaves and their pullback classes

Given representatives for the Picard group with pairings for their
sums, pullback defines an additive map. To recognize the class of a
product, cancel its second factor from the pairing for (c − b) + b. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
noncomputable section
variable {X Y Z : Scheme.{0}} {A B D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
set_option maxHeartbeats 1500000

structure PicardSystem (X : Scheme.{0}) (A : Type) [AddCommGroup A] where
  rep : A → X.Modules
  line : ∀ a, locallyFreeOne (rep a)
  onto : ∀ L : X.Modules, locallyFreeOne L → ∃ a, Nonempty (L ≅ rep a)
  faithful : ∀ a b, Nonempty (rep a ≅ rep b) → a = b
  add : ∀ {Z : Scheme.{0}} (j : Z ⟶ X) (a b : A),
    Nonempty (TensorPairing ((pullback j).obj (rep a))
      ((pullback j).obj (rep b)) ((pullback j).obj (rep (a+b))))

namespace PicardSystem
variable (P : PicardSystem X A) (Q : PicardSystem Y B) (R : PicardSystem Z D)

def product (a b : A) : TensorPairing (P.rep a) (P.rep b) (P.rep (a+b)) :=
  let I := pullbackId X
  (P.add (𝟙 X) a b).some.transport (I.app _).symm (I.app _).symm (I.app _)

theorem sum_of_pairing {a b c : A} (T : TensorPairing (P.rep a) (P.rep b) (P.rep c)) :
    a + b = c := by
  have S := P.product (c-b) b
  rw [sub_add_cancel] at S
  have e := P.faithful a (c-b) ⟨T.cancelRight S (P.line b)⟩
  rw [e,sub_add_cancel]

theorem pull_exists (f : Y ⟶ X) (a : A) :
    ∃ b, Nonempty ((pullback f).obj (P.rep a) ≅ Q.rep b) := by
  apply Q.onto
  intro y
  obtain ⟨U,h,e,t⟩ := P.line a (f y)
  exact ⟨f ⁻¹ᵁ U,h,_,inverseImage_frame f t⟩

def read (f : Y ⟶ X) (a : A) : B := (P.pull_exists Q f a).choose

def comparison (f : Y ⟶ X) (a : A) :
    (pullback f).obj (P.rep a) ≅ Q.rep (P.read Q f a) :=
  (P.pull_exists Q f a).choose_spec.some

theorem read_add (f : Y ⟶ X) (a b : A) :
    P.read Q f (a+b) = P.read Q f a + P.read Q f b :=
  (Q.sum_of_pairing ((P.add f a b).some.transport (P.comparison Q f a).symm
    (P.comparison Q f b).symm (P.comparison Q f (a+b)))).symm

def pullClass (f : Y ⟶ X) : A →+ B :=
  AddMonoidHom.mk' (P.read Q f) (P.read_add Q f)

theorem pull_iff (f : Y ⟶ X) (a : A) (b : B) :
    P.pullClass Q f a = b ↔ Nonempty ((pullback f).obj (P.rep a) ≅ Q.rep b) := by
  constructor
  · rintro rfl
    exact ⟨P.comparison Q f a⟩
  · rintro ⟨e⟩
    exact Q.faithful _ _ ⟨(P.comparison Q f a).symm ≪≫ e⟩

theorem pull_id (a : A) : P.pullClass P (𝟙 X) a = a :=
  (P.pull_iff P _ _ _).mpr ⟨(pullbackId X).app _⟩

theorem pull_comp (f : Y ⟶ X) (g : Z ⟶ Y) (a : A) :
    P.pullClass R (g ≫ f) a = Q.pullClass R g (P.pullClass Q f a) :=
  (P.pull_iff R _ _ _).mpr ⟨(pullbackComp g f).symm.app _ ≪≫
    (pullback g).mapIso (P.comparison Q f a) ≪≫ Q.comparison R g _⟩

theorem zero_of_frame {a : A} {v : Γ(P.rep a,⊤)} (h : LocalFrameMap.FrameOn (P.rep a) ⊤ v) :
    a = 0 := by
  have i := DeckValue.top_iso (P.rep 0)
  have j := DeckValue.top_iso (P.rep (0+a))
  have e : (0:A) = 0+a := P.faithful _ _ ⟨asIso (toOpen _ ⊤) ≪≫
    ((P.product 0 a).atFrame h).iso ≪≫ (asIso (toOpen _ ⊤)).symm⟩
  exact (e.trans (zero_add a)).symm

theorem pull_constant (f : Y ⟶ X) (x : X) (h : ∀ y, f y = x) (a : A) :
    P.pullClass Q f a = 0 := by
  obtain ⟨U,hx,e,t⟩ := P.line a x
  have eq : f ⁻¹ᵁ U = ⊤ := top_unique fun y _ => (show f y ∈ U by rw [h]; exact hx)
  have ex : ∃ v, LocalFrameMap.FrameOn ((pullback f).obj (P.rep a)) ⊤ v := by
    rw [← eq]
    exact ⟨_,inverseImage_frame f t⟩
  obtain ⟨v,hv⟩ := ex
  exact Q.zero_of_frame (frame_iso (P.comparison Q f a) hv)

end PicardSystem
end
end ACSP.Inversion.ProjectivePair.Cech
