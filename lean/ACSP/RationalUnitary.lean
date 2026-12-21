import ACSP.UnitaryGram

/-!
# The rational special unitary subgroup in matrix coordinates

The entries in the chosen quadratic field commute with one another.
Consequently the column convention for a left quaternionic module
gives a homomorphism to the usual matrix group.
-/
namespace ACSP.Picard
open Hermitian Hermitian.Form Matrix Module
open scoped Matrix
noncomputable section

abbrev Pairs (K : Type) [Field K] := ℚˣ × GL (Fin 3) K

variable {K D V : Type} [Field K] [DivisionRing D] [StarRing D]
    [AddCommGroup V] [Module D V] (H : Form D V) (ι : K →+* D) (b : Basis (Fin 3) D V)

def columns (x : H.special ι b) : SpecialLinearGroup (Fin 3) K :=
  ((special_iff ι b H x.val).mp x.property).choose

theorem columns_action (x : H.special ι b) :
    x.val.val = columnAction ι b (columns H ι b x) :=
  ((special_iff ι b H x.val).mp x.property).choose_spec

def toColumns : H.special ι b →* SpecialLinearGroup (Fin 3) K where
  toFun := columns H ι b
  map_one' := by
    apply columnAction_injective ι b ι.injective
    rw [← columns_action,map_one]
    rfl
  map_mul' x y := by
    apply columnAction_injective ι b ι.injective
    rw [map_mul,← columns_action,← columns_action,← columns_action]
    rfl

def rationalInclusion : H.special ι b →* Pairs K :=
  (1 : H.special ι b →* ℚˣ).prod
    (SpecialLinearGroup.toGL.comp (toColumns H ι b))

theorem rational_injective : Function.Injective (rationalInclusion H ι b) := by
  intro x y eq
  have m : columns H ι b x = columns H ι b y :=
    Subtype.ext (congrArg (fun g : Pairs K => g.2.val) eq)
  apply Subtype.ext
  apply Subtype.ext
  rw [columns_action,columns_action,m]

variable [StarRing K] {G : Matrix (Fin 3) (Fin 3) K}
    (st : ∀ x, star (ι x) = ι (star x)) (gram : ∀ i j, H.h (b i) (b j) = ι (G i j))

include st gram in
theorem rational_range (x : Pairs K) :
    x ∈ (rationalInclusion H ι b).range ↔ x.1 = 1 ∧ x.2.val.det = 1 ∧
      x.2.valᵀ * G * (starRingEnd K).mapMatrix x.2.val = G := by
  have iff := unitary_iff H b ι (starRingEnd K) G st gram ι.injective
  constructor
  · rintro ⟨y,rfl⟩
    refine ⟨rfl,(columns H ι b y).property,(iff _).mp ?_⟩
    change H.Preserves (columnAction ι b (columns H ι b y))
    rw [← columns_action]
    exact y.val.property
  rintro ⟨one,det,eq⟩
  let M : SpecialLinearGroup (Fin 3) K := ⟨x.2.val,det⟩
  let g : H.group := ⟨columnAction ι b M,(iff M).mpr eq⟩
  let y : H.special ι b := ⟨g,(special_iff ι b H g).mpr ⟨M,rfl⟩⟩
  have e : columns H ι b y = M :=
    columnAction_injective ι b ι.injective (columns_action H ι b y).symm
  refine ⟨y,Prod.ext one.symm (Units.ext ?_)⟩
  exact congrArg Subtype.val e

end
end ACSP.Picard
