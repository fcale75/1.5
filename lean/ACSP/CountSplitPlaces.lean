import ACSP.BinarySelmer
import ACSP.LocalMissingNorm

/-! # Lower bounds from places with two extensions -/
namespace ACSP.QuadraticForms
noncomputable section

open NumberField IsDedekindDomain HeightOneSpectrum TwoLines.PrimeGenerator
open SquareClasses
variable {F : Type} [Field F] [NumberField F] {d : F} [Fact (∀ r : F, r^2 ≠ d+0*r)]
local notation "E" => QuadraticAlgebra F d 0
local notation "ι" => algebraMap F (E)
local notation "N" => QuadraticAlgebra.norm (R := F) (a := d) (b := 0)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Pr" => HeightOneSpectrum (𝓞 (E))
local instance : NumberField E := NumberField.of_module_finite F E
variable {S : Set (HeightOneSpectrum (𝓞 F))}

theorem two_lifts {X Y Z : Type} [Finite X] [Finite Y] {i : X → Z} (hi : Function.Injective i) (f : Y → Z)
    (pick : ∀ x : X, ∃ y z : Y, f y = i x ∧ f z = i x ∧ y ≠ z) :
    2 * Nat.card X ≤ Nat.card Y := by
  choose a b ha hb ne using pick
  let g := Sum.elim a b
  have inj : Function.Injective g := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (hi ((ha x).symm.trans ((congrArg f h).trans (ha y))))
    · have eq := (ha x).symm.trans ((congrArg f h).trans (hb y))
      have e := hi eq
      subst y
      exact (ne x h).elim
    · have eq := (hb x).symm.trans ((congrArg f h).trans (ha y))
      have e := hi eq
      subst y
      exact (ne x h.symm).elim
    exact congrArg Sum.inr (hi ((hb x).symm.trans ((congrArg f h).trans (hb y))))
  rw [two_mul,← Nat.card_sum]
  exact Nat.card_le_card_of_injective _ inj

def nonsplit (d : F) (S : Set (HeightOneSpectrum (𝓞 F))) :=
  {v ∈ S | ¬ IsSquare (algebraMap F (v.adicCompletion F) d)}

theorem finite_place_bound (fin : S.Finite) :
    2 * S.ncard ≤ (nonsplit d S).ncard + (primesAbove (E) S).ncard := by
  classical
  let T := primesAbove (E) S
  let U := S \ nonsplit d S
  have : Finite S := fin.to_subtype
  have : Finite T := (finite_above fin).to_subtype
  have : Finite U := fin.sdiff.to_subtype
  choose a ha using (fun v : S => above (L := E) v.val)
  let b := fun u : U => conjugatePrime starRingAut (a ⟨u.val,u.property.1⟩)
  have hb (u : U) : (b u).under (𝓞 F) = u.val :=
    (conjugate_under _).trans (ha _)
  have diff (u : U) : b u ≠ a ⟨u.val,u.property.1⟩ := by
    apply moved_of_square (ha _)
    exact by_contra fun ns => u.property.2 ⟨u.property.1,ns⟩
  let g : S ⊕ U → T := Sum.elim
    (fun v => ⟨a v,show (a v).under (𝓞 F) ∈ S by rw [ha]; exact v.property⟩)
    (fun u => ⟨b u,show (b u).under (𝓞 F) ∈ S by rw [hb]; exact u.property.1⟩)
  let p := fun w : T => w.val.under (𝓞 F)
  have inj : Function.Injective g := by
    have no (v : S) (u : U) (h : g (.inl v) = g (.inr u)) : False := by
      have eq : v = ⟨u.val,u.property.1⟩ :=
        Subtype.ext ((ha v).symm.trans ((congrArg p h).trans (hb u)))
      subst v
      exact diff u (congrArg Subtype.val h.symm)
    rintro (v|v) (u|u) h
    · exact congrArg Sum.inl (Subtype.ext ((ha v).symm.trans ((congrArg p h).trans (ha u))))
    · exact (no v u h).elim
    · exact (no u v h.symm).elim
    exact congrArg Sum.inr (Subtype.ext ((hb v).symm.trans ((congrArg p h).trans (hb u))))
  have bound := Nat.card_le_card_of_injective g inj
  rw [Nat.card_sum,Nat.card_coe_set_eq,Nat.card_coe_set_eq,Nat.card_coe_set_eq] at bound
  have sub : nonsplit d S ⊆ S := fun _ h => h.1
  have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard S (nonsplit d S) fin
  rw [Set.inter_eq_self_of_subset_right sub] at h
  unfold T U at bound
  omega

end
end ACSP.QuadraticForms

