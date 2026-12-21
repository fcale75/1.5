import ACSP.SpectralSupport

/-! # Taking fixed vectors commutes with localization for finite orbits

Only the orbit of the numerator is needed. For each of its finitely
many translates, clear the denominator in the equality of fractions.
The product of these denominators yields one fixed numerator.
-/
namespace ACSP.Picard
open IsLocalizedModule
noncomputable section
variable {R V B G : Type} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup B] [Module R B] (S : Submonoid R)

theorem common_multiplier {T : Set V} (fin : T.Finite) (x : V)
    (h : ∀ y ∈ T, ∃ a : S, a • y = a • x) :
    ∃ b : S, ∀ y ∈ T, b • y = b • x := by
  induction T, fin using Set.Finite.induction_on with
  | empty => exact ⟨1,fun _ hy => hy.elim⟩
  | @insert y U _ _ ih =>
    obtain ⟨a,ha⟩ := h y (Set.mem_insert _ _)
    obtain ⟨b,hb⟩ := ih (fun z hz => h z (Set.mem_insert_of_mem _ hz))
    refine ⟨a*b,?_⟩
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl|hu
    · rw [mul_comm,mul_smul,mul_smul,ha]
    rw [mul_smul,mul_smul,hb z hu]

abbrev fractionMap (f : B →ₗ[R] V) : LocalizedModule S B →ₗ[R] LocalizedModule S V :=
  IsLocalizedModule.map S (LocalizedModule.mkLinearMap S B) (LocalizedModule.mkLinearMap S V) f

def localizedFixed (a : G → Module.End R V) : Submodule R (LocalizedModule S V) where
  carrier := {x | ∀ g, fractionMap S (a g) x = x}
  zero_mem' _ := map_zero _
  add_mem' hx hy g := by rw [map_add,hx g,hy g]
  smul_mem' c _ hx g := by rw [map_smul,hx g]

variable (f : B →ₗ[R] V) (a : G → Module.End R V)
    (finite : ∀ x, (Set.range (fun g => a g x)).Finite)
    (fixed : ∀ x, x ∈ f.range ↔ ∀ g, a g x = x)

include finite fixed in
theorem range_localized_fixed : (fractionMap S f).range = localizedFixed S a := by
  let i := LocalizedModule.mkLinearMap S V
  let j := LocalizedModule.mkLinearMap S B
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨⟨y,s⟩,rfl⟩ := mk'_surjective S j x
    intro g
    change fractionMap S (a g) (fractionMap S f (mk' j y s)) = fractionMap S f (mk' j y s)
    rw [fractionMap,fractionMap,map_mk',map_mk',(fixed (f y)).mp ⟨y,rfl⟩ g]
  intro x hx
  obtain ⟨⟨y,s⟩,rfl⟩ := mk'_surjective S i x
  have each : ∀ z ∈ Set.range (fun g => a g y), ∃ b : S, b • z = b • y := by
    rintro _ ⟨g,rfl⟩
    have eq : fractionMap S (a g) (mk' i y s) = mk' i y s := hx g
    rw [fractionMap,map_mk'] at eq
    obtain ⟨b,hb⟩ := (mk'_eq_mk'_iff i _ _ s s).mp eq.symm
    exact ⟨b*s,by rw [mul_smul,mul_smul]; exact hb⟩
  obtain ⟨b,hb⟩ := common_multiplier S (finite y) y each
  have mem : b • y ∈ f.range := by
    apply (fixed _).mpr
    intro g
    rw [Submonoid.smul_def,map_smul]
    exact hb _ ⟨g,rfl⟩
  obtain ⟨z,hz⟩ := mem
  refine ⟨mk' j z (b*s),?_⟩
  change fractionMap S f (mk' j z (b*s)) = mk' i y s
  rw [fractionMap,map_mk',hz,mk'_cancel_left]

def fixedLocalization (inj : Function.Injective f)
    (finite : ∀ x, (Set.range (fun g => a g x)).Finite)
    (fixed : ∀ x, x ∈ f.range ↔ ∀ g, a g x = x) :
    LocalizedModule S B ≃ₗ[R] localizedFixed S a :=
  (LinearEquiv.ofInjective (fractionMap S f)
    (IsLocalizedModule.map_injective S _ _ f inj)).trans
    (LinearEquiv.ofEq _ _ (range_localized_fixed S f a finite fixed))

end
end ACSP.Picard
