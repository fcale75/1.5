import ACSP.JointTranslations

/-! # Local translations at a division place with trivial central character

At the given level any element with unit norm acts trivially. A scalar
of norm t² acts trivially too. Hence translations factor through the
local multiplicative group modulo units and squares. -/
namespace ACSP.ClassSet
open Module
noncomputable section
variable {A D T K : Type} [Group A] [Group D] [CommGroup T] [Field K]
    {Γ U : Subgroup A} {i : D →* A} {n : D →* T} {O : Subgroup T}

structure NormTranslations (U : Subgroup A) (i : D →* A) (n : D →* T) (O : Subgroup T) : Prop where
  onto : Function.Surjective n
  normalizes : ∀ g, i g ∈ Subgroup.normalizer (U : Set A)
  units : ∀ g, n g ∈ O → i g ∈ U
  squares : ∀ t : T, ∃ g, n g = t^2 ∧ i g ∈ U

namespace NormTranslations
variable (H : NormTranslations U i n O)
include H

theorem same {g h : D} (eq : n g = n h) :
    translate K Γ U (i g) = translate K Γ U (i h) := by
  apply LinearMap.ext
  apply Balls.equal_translate
  rw [← map_inv,← map_mul]
  exact H.units _ (by rw [map_mul,map_inv,eq,inv_mul_cancel]; exact O.one_mem)

theorem product (g h : D) : translate K Γ U (i (g*h)) =
    translate K Γ U (i g) * translate K Γ U (i h) := by
  apply LinearMap.ext
  intro f
  funext c
  rw [End.mul_apply,← DoubleCoset.out_eq' c,translate_apply (H.normalizes _),
    translate_apply (H.normalizes _),translate_apply (H.normalizes _),map_mul,mul_assoc]

theorem commute (g h : D) : Commute (translate K Γ U (i g)) (translate K Γ U (i h)) := by
  rw [Commute,SemiconjBy,← H.product,← H.product]
  exact H.same (by rw [map_mul,map_mul,mul_comm])

theorem identity {g : D} (hg : i g ∈ U) : translate K Γ U (i g) = 1 := by
  apply LinearMap.ext
  intro f
  funext c
  rw [← DoubleCoset.out_eq' c,translate_apply (H.normalizes _)]
  exact congrArg f (DoubleCoset.eq.mpr ⟨1,Γ.one_mem,_,U.inv_mem hg,by simp [mul_assoc]⟩)

theorem square (g : D) : translate K Γ U (i g) ^ 2 = 1 := by
  obtain ⟨z,e,h⟩ := H.squares (n g)
  rw [pow_two,← H.product,H.same (g := g*g) (h := z) (by rw [e,map_mul,pow_two])]
  exact H.identity h

theorem finite_order (g : D) : IsOfFinOrder (translate K Γ U (i g)) :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,H.square g⟩

omit H in
theorem cross {x y : A} (hx : x ∈ Subgroup.normalizer (U : Set A))
    (hy : y ∈ Subgroup.normalizer (U : Set A)) (e : Commute x y) :
    Commute (translate K Γ U x) (translate K Γ U y) := by
  apply LinearMap.ext
  intro f
  funext c
  rw [End.mul_apply,End.mul_apply,← DoubleCoset.out_eq' c,translate_apply hx,translate_apply hy,
    translate_apply hy,translate_apply hx,mul_assoc,mul_assoc,e.eq]

end NormTranslations
end
end ACSP.ClassSet
