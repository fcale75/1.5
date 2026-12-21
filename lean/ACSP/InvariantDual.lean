import ACSP.CentralAbelian
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # Evaluating on the invariant characters

If the action on the abelianization is trivial, the invariant
characters separate its points. For a finite group of characters,
evaluation embeds the abelianization in its finite dual.
-/
namespace ACSP.Kernel
noncomputable section
variable {E C : Type} [Group E] [Group C] [TopologicalSpace C]
    [NonarchimedeanGroup C] [MulDistribMulAction E C]

def abCharacter (f : circleGroup E C) : Ab C →+ Circle :=
  let χ := MonoidHom.mk' (fun y => Multiplicative.ofAdd (f.val y))
    (fun y z => congrArg Multiplicative.ofAdd (f.property.1 y z))
  have : T2Space (Multiplicative Circle) := inferInstanceAs (T2Space Circle)
  MonoidHom.toAdditive (descended χ f.property.2.1)

def evalChar (a : Ab C) : AddChar (circleGroup E C) _root_.Circle where
  toFun f := AddCircle.toCircle (abCharacter f a)
  map_zero_eq_one' := by
    obtain ⟨x,rfl⟩ := q_surject a
    exact AddCircle.toCircle_zero (T := 1)
  map_add_eq_mul' f g := by
    obtain ⟨x,rfl⟩ := q_surject a
    exact AddCircle.toCircle_add (f.val x) (g.val x)

def evalHom (E C : Type) [Group E] [Group C] [TopologicalSpace C]
    [NonarchimedeanGroup C] [MulDistribMulAction E C] :
    Ab C →+ AddChar (circleGroup E C) _root_.Circle :=
  AddMonoidHom.mk' evalChar (by
    intro a b
    apply AddChar.ext
    intro f
    rw [AddChar.add_apply]
    change AddCircle.toCircle (abCharacter f (a+b)) = _
    rw [map_add,AddCircle.toCircle_add]
    rfl)

theorem eval_injective (central : ∀ (g : E) (x : C), q C (g • x) = q C x) :
    Function.Injective (evalHom E C) := by
  have : T2Space (Ab C) := hausdorff
  have : NonarchimedeanAddGroup (Ab C) := open_basis
  apply (injective_iff_map_eq_zero _).mpr
  intro a zero
  by_contra nz
  obtain ⟨f,lc,nf⟩ := Characters.separate nz
  let χ := fun y : C => f (Additive.ofMul (q C y))
  have localχ : IsLocallyConstant χ := lc.comp_continuous
    (show Continuous (fun z : C => Additive.ofMul (q C z)) from QuotientGroup.continuous_mk)
  let b : circleGroup E C :=
    ⟨fun y => toCircle (χ y),fun y z => by simp only [χ,map_mul,ofMul_mul,map_add],
      (localχ.comp toCircle).continuous,fun g y => by simp only [χ,central]⟩
  obtain ⟨x,rfl⟩ := q_surject a
  have eq : AddCircle.toCircle (b.val x) = 1 := DFunLike.congr_fun zero b
  have inj := (AddCircle.homeomorphCircle (by norm_num : (1:ℝ) ≠ 0)).injective
  have z : b.val x = 0 := by
    apply inj
    rw [AddCircle.homeomorphCircle_apply,AddCircle.homeomorphCircle_apply,eq,AddCircle.toCircle_zero]
  exact nf (toCircle_injective (z.trans (map_zero toCircle).symm))

theorem ab_dvd_characters (central : ∀ (g : E) (x : C), q C (g • x) = q C x) :
    Nat.card (Ab C) ∣ (circleCharacters E C).ncard := by
  rw [← Nat.card_coe_set_eq]
  change Nat.card (Ab C) ∣ Nat.card (circleGroup E C)
  by_cases h : Nat.card (circleGroup E C) = 0
  · rw [h]
    exact dvd_zero _
  have := Nat.finite_of_card_ne_zero h
  let := Fintype.ofFinite (circleGroup E C)
  let e := (AddChar.circleEquivComplex (α := circleGroup E C))
  have inj := e.injective.comp (eval_injective central)
  apply (AddSubgroup.card_dvd_of_injective (e.toAddMonoidHom.comp (evalHom E C)) inj).trans
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,AddChar.card_eq]

/-- Every invariant character is determined by its values on the abelianization. -/
def dualChar (f : circleGroup E C) : AddChar (Ab C) _root_.Circle where
  toFun a := AddCircle.toCircle (abCharacter f a)
  map_zero_eq_one' := by rw [map_zero,AddCircle.toCircle_zero]
  map_add_eq_mul' a b := by rw [map_add,AddCircle.toCircle_add]

theorem dual_injective : Function.Injective (dualChar (E := E) (C := C)) := by
  intro f g eq
  apply Subtype.ext
  funext x
  have inj := (AddCircle.homeomorphCircle (by norm_num : (1:ℝ) ≠ 0)).injective
  apply inj
  rw [AddCircle.homeomorphCircle_apply,AddCircle.homeomorphCircle_apply]
  exact DFunLike.congr_fun eq (Additive.ofMul (q C x))

theorem ab_card_characters (central : ∀ (g : E) (x : C), q C (g • x) = q C x) :
    Nat.card (Ab C) = (circleCharacters E C).ncard := by
  have dvd := ab_dvd_characters central
  rw [← Nat.card_coe_set_eq] at dvd ⊢
  change Nat.card (Ab C) = Nat.card (circleGroup E C)
  change Nat.card (Ab C) ∣ Nat.card (circleGroup E C) at dvd
  by_cases h : Nat.card (Ab C) = 0
  · rw [h] at dvd ⊢
    exact (zero_dvd_iff.mp dvd).symm
  have := Nat.finite_of_card_ne_zero h
  let := Fintype.ofFinite (Ab C)
  let e := AddChar.circleEquivComplex (α := Ab C)
  have inj := e.injective.comp (dual_injective (E := E) (C := C))
  have := Finite.of_injective _ inj
  refine le_antisymm (Nat.le_of_dvd Nat.card_pos dvd) ?_
  apply (Nat.card_le_card_of_injective _ inj).trans
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,AddChar.card_eq]

/-- With finitely many invariant characters, evaluation realizes the
abelianization as their full Pontryagin dual. -/
theorem eval_bijective (central : ∀ (g : E) (x : C), q C (g • x) = q C x)
    [Finite (circleGroup E C)] : Function.Bijective (evalHom E C) := by
  let := Fintype.ofFinite (circleGroup E C)
  let e := AddChar.circleEquivComplex (α := circleGroup E C)
  have card := ab_card_characters central
  rw [← Nat.card_coe_set_eq] at card
  change Nat.card (Ab C) = Nat.card (circleGroup E C) at card
  have := Nat.finite_of_card_ne_zero (card.trans_ne Nat.card_pos.ne')
  have eq : Nat.card (Ab C) = Nat.card (AddChar (circleGroup E C) _root_.Circle) := by
    rw [card,Nat.card_congr e.toEquiv,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,AddChar.card_eq]
  have := Finite.of_injective _ e.injective
  exact (Nat.bijective_iff_injective_and_card _).mpr ⟨eval_injective central,eq⟩

end
end ACSP.Kernel
