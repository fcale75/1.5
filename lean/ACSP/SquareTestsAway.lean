import ACSP.QuadraticClassification

/-! # Finite square tests allowing odd valuation at one chosen place -/
namespace ACSP.QuadraticForms
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles Filter Hecke
open scoped NumberField.AdeleRing Classical
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]ˣ
local notation "Kᵥ" v:max => HeightOneSpectrum.adicCompletion F v
local notation "ιᵥ" v:max => algebraMap F (HeightOneSpectrum.adicCompletion F v)
variable {S : Set (HeightOneSpectrum (𝓞 F))}
 {q : HeightOneSpectrum (𝓞 F)}
open LocalGroups TwoLines

def TestsOff (q : Pl) (S : Set Pl) : Prop :=
  ∀ a ∈ evenAway F {q}, (∀ v ∈ S, v ≠ q → IsSquare (localization v a)) → IsSquare a

theorem tests_off (q : Pl) : ∃ S : Set Pl, S.Finite ∧ TestsOff q S := by
  let L := squareClass F '' evenAway F {q} \ {1}
  have fin : L.Finite := (number_field (K := F) (C := Classes F)
    (squareClass F) squareClass_sq (Set.finite_singleton q)).sdiff
  have witness (x : L) : ∃ v : Pl, v ≠ q ∧ onClasses (localization v) x.val ≠ 1 := by
    obtain ⟨a,_,e⟩ := x.property.1
    have ns : ¬ IsSquare a.val := fun h => x.property.2 (e.symm.trans ((class_one a).mpr h))
    obtain ⟨χ,_,ne,k⟩ := norm_character ns
    obtain ⟨v,out,_,_,n,_⟩ := inert_detection ns k ne (Set.finite_singleton q)
    refine ⟨v,out,?_⟩
    rw [← e,onClasses_apply]
    exact fun h => n ((class_one _).mp h)
  have := fin.to_subtype
  choose v away detect using witness
  refine ⟨Set.range v,Set.finite_range _,?_⟩
  intro a ha h
  rw [units_square_iff,← class_one]
  by_contra bad
  let x : L := ⟨_,⟨a,ha,rfl⟩,bad⟩
  exact detect x ((class_one _).mpr ((units_square_iff _).mp (h _ ⟨x,rfl⟩ (away x))))

theorem TestsOff.mono {T : Set Pl} (tests : TestsOff q S) (sub : S ⊆ T) : TestsOff q T :=
  fun a ha h => tests a ha (fun v hv => h v (sub hv))

theorem TestsOff.unit (tests : TestsOff q S) (a : sUnits S)
    (loc : ∀ v ∈ S, v ≠ q → IsSquare (localization v a.val)) : IsSquare a.val := by
  refine tests _ ?_ loc
  intro v hv
  by_cases mem : v ∈ S
  · exact even_at_square (loc v mem hv)
  rw [a.property v mem,toAdd_one]
  exact Even.zero

end
end ACSP.QuadraticForms
