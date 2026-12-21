import ACSP.QuadraticInertia

/-! # Identifying the two images of inertia and of local units -/
namespace ACSP.QuadraticForms
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum FiniteIdeles Hecke LocalGroups TwoLines
open LocalQuaternion LocalInertia IsUltrametricDist
open scoped NumberField.AdeleRing Classical
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  LocalInertia.closureNorm LocalInertia.ultra FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F] {q : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]ˣ
local notation "K" => q.adicCompletion F
local notation "Ω" => AlgebraicClosure (q.adicCompletion F)
local notation "ι" => algebraMap K Ω
variable {P : FrobeniusPlaces F} {a : Fˣ} {η : Galois F →* C2} {χ : 𝔸ᶠ[F]ˣ →* C2}
local notation "j" => algebraMap F K

def SupportedUnits (q : Pl) : Set Ad :=
  {z | Supported q z ∧ z ∈ (integral F).units}

theorem one_supported (q : Pl) : (1 : Ad) ∈ SupportedUnits q :=
  ⟨fun _ _ => rfl,(integral F).units.one_mem⟩

theorem supported_unit_iff :
    (∀ z ∈ SupportedUnits q, χ z = 1) ↔
    ∀ x : (K)ˣ, ‖x.val‖ = 1 → χ (atOnePlace q x) = 1 := by
  constructor
  · intro h x hx
    apply h
    refine ⟨supported_single q x,(units_iff _).mpr ?_⟩
    intro v
    by_cases e : v = q
    · subst v
      exact (localValue_one q x).mpr (Valued.toNormedField.norm_eq_one_iff.mp hx)
    exact (supported_single q x).outside v e
  rintro h z ⟨s,u⟩
  have e : ‖(component q z).val‖ = 1 := by
    rw [Valued.toNormedField.norm_eq_one_iff,component_val,← coe_val,(units_iff _).mp u q,
      WithZero.coe_one]
  simpa only [atOnePlace_eq q s] using h _ e

theorem norm_inertia (ar : P.arithmetic) (root : RootCharacter η a)
    (ns : ¬ IsSquare a.val) (ne : χ ≠ 1) (ker : globalNormSubgroup a.val ≤ χ.ker) (q : Pl) :
    (∀ g ∈ P.inertiaGroup q, η g = 1) ↔ ∀ z ∈ SupportedUnits q, χ z = 1 := by
  by_cases split : IsSquare (algebraMap F (q.adicCompletion F) a.val)
  · constructor
    · exact fun _ z hz => ker (split_supported a.ne_zero split hz.1)
    rintro _ _ ⟨g,_,rfl⟩
    exact (root.split_iff (P.completion q)).mpr split g
  rw [inertia_even_iff ar root split,supported_unit_iff]
  have h : ∃ x, (χ.comp (atOnePlace q)) x ≠ 1 := norm_detects ns ker ne split
  rw [show (∀ x : (q.adicCompletion F)ˣ, ‖x.val‖ = 1 → χ (atOnePlace q x) = 1) ↔ _
    from trivial_units_iff h]
  simp only [MonoidHom.comp_apply,local_norm_kernel ns ker ne]

theorem same_sign_images {G H : Type} [Group G] [Group H] (f : G →* C2) (g : H →* C2)
    {U : Set G} {V : Set H} (u : 1 ∈ U) (v : 1 ∈ V)
    (e : (∀ x ∈ U, f x = 1) ↔ ∀ y ∈ V, g y = 1) : f '' U = g '' V := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    by_cases h : f x = 1
    · exact ⟨1,v,(map_one g).trans h.symm⟩
    have n := mt e.mpr (fun t => h (t x hx))
    push Not at n
    obtain ⟨y,hy,ny⟩ := n
    exact ⟨y,hy,quadratic_eq ny h⟩
  rintro _ ⟨y,hy,rfl⟩
  by_cases h : g y = 1
  · exact ⟨1,u,(map_one f).trans h.symm⟩
  have n := mt e.mp (fun t => h (t y hy))
  push Not at n
  obtain ⟨x,hx,nx⟩ := n
  exact ⟨x,hx,quadratic_eq nx h⟩

end
end ACSP.QuadraticForms
