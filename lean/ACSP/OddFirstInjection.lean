import ACSP.CechFirstComposition
import ACSP.DeckLineBundle
import ACSP.SectionOfProjection

/-! # Injection of first cohomology under an odd cover

A primitive upstairs can be summed over the deck group to descend it.
In characteristic two the sum over a group of odd order acts as the
identity on the original cocycle. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
open Scheme.Modules
noncomputable section
variable {X Y : Scheme.{0}} {k : Type} [Field k] [CharP k 2]
    {o : X} {w : Y} {s : X ⟶ X} {v : Y ⟶ Y}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    (D : Atlas X s o) (E : Atlas Y v w) {f : Y ⟶ X} {M : X.Modules} {N : Y.Modules}
    {G : Type} [Group G] [Fintype G]

set_option maxHeartbeats 800000

theorem InvariantSections.first_injective {P : X.Modules}
    (A : InvariantSections p M P G) (odd : Odd (Fintype.card G)) :
    Function.Injective (firstMap p D A.pull) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨c,rfl⟩ := (delta p D M).range.mkQ_surjective x
  change (delta p D P).range.mkQ (onCycles p D A.pull c) = 0 at hx
  obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx
  obtain ⟨z,hz⟩ := A.exact_downstairs D odd 0 c.val ⟨b,congrArg Subtype.val hb⟩
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨z,Subtype.ext hz⟩

theorem firstMap_injective_iso {P : X.Modules} (a : M ⟶ P) [IsIso a] :
    Function.Injective (firstMap p D a) := by
  have h (x : firstCohomology p D M) :
      firstMap p D (inv a) (firstMap p D a x) = x := by
    rw [firstMap_comp,IsIso.hom_inv_id,firstMap_identity]
  exact Function.LeftInverse.injective h

theorem pullFirstOver_injective (hf : f ≫ p = q) (van : affineAcyclic N)
    (a : M ⟶ (pushforward f).obj N) (inj : Function.Injective (firstMap p D a)) :
    Function.Injective (pullFirstOver hf D E van a) := by
  subst q
  exact (firstEdge p D E f N van).property.comp inj

open LocalFrameMap

theorem odd_pull_injective [IsFinite f] [Etale f] [Surjective f] (hf : f ≫ p = q)
    (T : Translations f G) (odd : Odd (Fintype.card G)) (free : locallyFreeOne M)
    (e : (pullback f).obj M ≅ N) (van : affineAcyclic N) :
    Function.Injective (pullFirstOver hf D E van (alongSection e)) := by
  apply pullFirstOver_injective D E hf van
  have inj : Function.Injective (firstMap p D (LocalFrameMap.pull f M)) :=
    (T.invariants p free).first_injective D odd
  intro x y eq
  apply inj
  apply firstMap_injective_iso D ((pushforward f).map e.hom)
  rw [firstMap_comp,firstMap_comp]
  unfold alongSection at eq
  rw [Adjunction.homEquiv_unit] at eq
  exact eq

end
end ACSP.Inversion.ProjectivePair.Cech

