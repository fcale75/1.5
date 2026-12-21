import ACSP.NarrowOrder

/-! # A locally constant quadratic character factors through a finite level -/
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

open RestrictedProduct

theorem finite_support {A : Type} [Group A] {χ : Ad →* A} (lc : IsLocallyConstant χ) :
    ∃ T : Set Pl, T.Finite ∧ ∀ x : Ad, x ∈ (integral F).units →
      (∀ v ∈ T, component v x = 1) → χ x = 1 := by
  let U := fun v : Pl => (localUnits v : Set (Kᵥ v)ˣ)
  let f := structureMap (fun v : Pl => (Kᵥ v)ˣ) U cofinite
  let z : ∀ v, U v := fun v => ⟨1,(localUnits v).one_mem⟩
  have ct : Continuous f := isEmbedding_structureMap.continuous
  have op := (lc.isOpen_fiber 1).preimage ((assemble_continuous F).comp ct)
  have one : χ ((coordinates F).symm (f z)) = 1 := by
    rw [show f z = 1 from rfl,map_one,map_one]
  obtain ⟨T,D,h,sub⟩ := isOpen_pi_iff.mp op z one
  refine ⟨T,T.finite_toSet,?_⟩
  intro x hx e
  let y : ∀ v, U v := fun v => ⟨component v x,⟨hx.1 v,hx.2 v⟩⟩
  have m : y ∈ (T : Set Pl).pi D := by
    intro v hv
    rw [show y v = z v from Subtype.ext (e v hv)]
    exact (h v hv).2
  have eq : χ ((coordinates F).symm (coordinates F x)) = 1 := sub m
  rwa [MulEquiv.symm_apply_apply] at eq

theorem quadratic_level {χ : Ad →* C2} (lc : IsLocallyConstant χ)
    (pos : ∀ a ∈ positiveElements F, χ ((data F).δ a) = 1) :
    ∃ T : Set Pl, T.Finite ∧ ∀ S : Set Pl, S.Finite → T ⊆ S → narrowSquares S ≤ χ.ker := by
  obtain ⟨T,ft,h⟩ := finite_support lc
  refine ⟨T,ft,?_⟩
  intro S fin sub
  apply sup_le
  · rintro _ ⟨a,ha,rfl⟩
    exact pos a ha
  intro x hx
  have roots (v : Pl) (hv : v ∈ S) : ∃ u : (Kᵥ v)ˣ, component v x = u^2 := by
    have hv' := hx.1 v hv
    rwa [map_zero,zero_binary,← units_square_iff,isSquare_iff_exists_sq] at hv'
  choose! r hr using roots
  let w := prescribe fin.toFinset r
  have clear (v : Pl) (hv : v ∈ S) : component v (x / w^2) = 1 := by
    have e : component v w = r v := prescribe_inside _ _ v (fin.mem_toFinset.mpr hv)
    rw [map_div,map_pow,e,hr v hv,div_self']
  have m : x / w^2 ∈ (integral F).units := by
    apply (units_iff _).mpr
    intro v
    by_cases hv : v ∈ S
    · apply WithZero.coe_injective
      rw [coe_val,← component_val,clear v hv,Units.val_one,map_one,WithZero.coe_one]
    have e : val v w = 1 := prescribe_outside _ _ v (by simpa using hv)
    rw [map_div,map_pow,e,one_pow,div_one,hx.2 v hv]
  have eq := h _ m (fun v hv => clear v (sub hv))
  rwa [map_div,map_pow,(by decide : ∀ t : C2, t^2 = 1) (χ w),div_one] at eq

end
end ACSP.QuadraticForms
