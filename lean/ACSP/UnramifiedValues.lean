import ACSP.RootCharacter

/-!
# Quadratic characters unramified outside a finite set

The local input is that the normalized valuation extends with
value group ℤ to the field fixed by inertia. The image of the list
of characters injects into the Selmer group.
-/
namespace ACSP.TwoLines
open NumberField IsDedekindDomain SquareClasses
noncomputable section

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    {χ : Quadratic Gal(Ω/K)}
    {I : HeightOneSpectrum (𝓞 K) → Subgroup Gal(Ω/K)}
    {S : Set (HeightOneSpectrum (𝓞 K))}

def UnramifiedValues (I : HeightOneSpectrum (𝓞 K) → Subgroup Gal(Ω/K))
    (S : Set (HeightOneSpectrum (𝓞 K))) : Prop :=
  ∀ v, v ∉ S → ∃ w : (IntermediateField.fixedField (I v))ˣ →* Multiplicative ℤ,
    ∀ a : Kˣ, w (Units.map (algebraMap K (IntermediateField.fixedField (I v))).toMonoidHom a) =
      v.valuationOfNeZero a

theorem RootCharacter.even {a : Kˣ} (h : RootCharacter χ a)
    (values : UnramifiedValues I S) (unram : outside I S ≤ χ.ker) : a ∈ evenAway K S := by
  obtain ⟨y,sq,act⟩ := h
  intro v hv
  obtain ⟨w,hw⟩ := values v hv
  have sub : I v ≤ χ.ker :=
    le_trans (le_iSup_of_le v (le_iSup (fun _ : v ∉ S => I v) hv)) unram
  let E := IntermediateField.fixedField (I v)
  let z : E := ⟨y,(IntermediateField.mem_fixedField_iff _ _).mpr
    fun g hg => (act g).mp (sub hg)⟩
  have nz : z ≠ 0 := by
    intro e
    have ez : y = 0 := congrArg Subtype.val e
    rw [ez,zero_pow (by decide : 2 ≠ 0)] at sq
    exact (map_ne_zero _).mpr a.ne_zero sq.symm
  let u := Units.mk0 z nz
  have eq : u ^ 2 = Units.map (algebraMap K E).toMonoidHom a := by
    apply Units.ext
    apply Subtype.ext
    exact sq
  rw [← hw,← eq,map_pow,pow_two]
  exact ⟨(w u).toAdd,rfl⟩

theorem finite_quadratic_list [IsGalois K Ω] [CharZero Ω] (fin : S.Finite)
    (values : UnramifiedValues I S) : (quadraticList I S).Finite := by
  choose a ha using fun χ : quadraticList I S =>
    root_character χ.property.1 χ.property.2.1
  let _ := finite_selmer (K := K) fin
  let f : quadraticList I S → selmerGroup (S := S) (K := K) (n := 2) :=
    fun χ => ⟨squareClass K (a χ), (selmer_mem _ _).mpr
      ((ha χ).even values χ.property.2.2)⟩
  exact Set.finite_coe_iff.mp (Finite.of_injective f fun χ ψ e =>
    Subtype.ext ((ha χ).unique (ha ψ) (congrArg Subtype.val e)))

end
end ACSP.TwoLines
