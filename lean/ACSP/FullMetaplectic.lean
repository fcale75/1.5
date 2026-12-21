import ACSP.OmitRealPlaces
import ACSP.InvariantDual
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-! # The all-place metaplectic kernel over a totally real field -/
namespace ACSP.Kernel
noncomputable section
open Topology Filter Set
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open NumberField NumberField.InfinitePlace
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

set_option backward.isDefEq.respectTransparency false in
/-- The only roots of unity are the two signs, also in even degree. -/
theorem real_torsion_order (F : Type) [Field F] [NumberField F] [IsTotallyReal F] :
    Units.torsionOrder F = 2 := by
  have real : 0 < nrRealPlaces F := by
    rw [← IsTotallyReal.finrank]
    exact Module.finrank_pos
  let n : Units.torsion F := ⟨-1,neg_one_mem_torsion⟩
  apply (Nat.card_eq_two_iff' (1 : Units.torsion F)).mpr
  refine ⟨n,by change n ≠ 1; rw [← Subtype.coe_ne_coe]; simp [n],?_⟩
  intro x hx
  have le : orderOf (x : (𝓞 F)ˣ) ≤ 2 := by
    by_contra! high
    rw [← orderOf_units,← orderOf_submonoid] at high
    exact real.ne' (IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt high
      (IsPrimitiveRoot.orderOf (x.1 : F)))
  have pos : 0 < orderOf (x : (𝓞 F)ˣ) :=
    orderOf_pos_iff.mpr ((CommGroup.mem_torsion x.1).mp x.2)
  have ne : orderOf (x : (𝓞 F)ˣ) ≠ 1 :=
    fun h => hx (Subtype.ext (orderOf_eq_one_iff.mp h))
  have e : orderOf (x : (𝓞 F)ˣ) = 2 := by omega
  rw [← orderOf_units,CharP.orderOf_eq_two_iff 0 (by decide)] at e
  apply Subtype.ext
  exact Units.ext (by simpa [n] using e)

abbrev RootDual (F : Type) [Field F] := AddChar (Additive (Units.torsion F)) _root_.Circle

theorem real_root_dual (F : Type) [Field F] [NumberField F] [IsTotallyReal F] :
    Nat.card (RootDual F) = 2 := by
  let := Fintype.ofFinite (Units.torsion F)
  let e := AddChar.circleEquivComplex (α := Additive (Units.torsion F))
  rw [Nat.card_congr e.toEquiv,Nat.card_eq_fintype_card,AddChar.card_eq,← Nat.card_eq_fintype_card]
  exact real_torsion_order F

variable {R : Type} [Group R] [SecondCountableTopology G]
variable {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [SimplyConnectedSpace L] [LocallyPathConnectedSpace L] [SecondCountableTopology L]
    [BaireSpace L] [BaireSpace (L × L)]

theorem omit_real_places (ρ : R →* G) (σ : R →* L)
    (size : Nat.card (MeasurableMeta (ρ.prod σ)) = 2) :
    Nat.card (MeasurableMeta ρ) = 2 := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  have h : Nat.card (BorelKernel (ρ.prod σ)) = 2 := by
    unfold MeasurableMeta at size
    rw [← BorelSpace.measurable_eq (α := G × L)] at size
    exact size
  have bij : Function.Bijective (finiteInflation ρ σ) :=
    ⟨finiteInflation_injective ρ σ,fun z => finiteInflation_lift ρ σ z (killed_by_two h z)⟩
  exact (Nat.card_congr (Equiv.ofBijective _ bij)).trans h

theorem finite_metaplectic (ρ : R →* G) (σ : R →* L)
    (pr : Nonempty (MeasurableMeta (ρ.prod σ) ≃+ RootDual F)) :
    Nat.card (MeasurableMeta ρ) = 2 := by
  obtain ⟨e⟩ := pr
  exact omit_real_places ρ σ ((Nat.card_congr e.toEquiv).trans (real_root_dual F))

end
end ACSP.Kernel
