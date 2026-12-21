import ACSP.NarrowRestriction

/-! # The norm character detects each nonsplit finite place -/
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

variable {d : F} {χ : 𝔸ᶠ[F]ˣ →* C2}

theorem square_at_trivial (lc : IsLocallyConstant χ)
    (pos : ∀ a ∈ positiveElements F, χ ((data F).δ a) = 1)
    (ne : χ ≠ 1) (triv : ∀ x : (Kᵥ q)ˣ, χ (atOnePlace q x) = 1) :
    ∃ b : F, ¬ IsSquare b ∧ IsSquare ((ιᵥ q) b) ∧ globalNormSubgroup b ≤ χ.ker := by
  obtain ⟨U,fu,k⟩ := quadratic_level lc pos
  obtain ⟨V,fv,off⟩ := tests_off q
  obtain ⟨T,sub,fin,two,pr,tests⟩ := sufficient_level ((fu.union fv).insert q)
  have hq : q ∈ T := sub (Set.mem_insert _ _)
  let ψ := QuotientGroup.lift (narrowSquares T) χ (k T fin (fun _ h => sub (Or.inr (Or.inl h))))
  have nt : ψ ≠ 1 := by
    intro h
    exact ne (MonoidHom.ext fun x => DFunLike.congr_fun h (QuotientGroup.mk' (narrowSquares T) x))
  have tr : (localNarrow hq).range ≤ ψ.ker := by
    rintro _ ⟨z,rfl⟩
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective _ z
    exact triv y
  obtain ⟨x,sq,h⟩ := narrow_restriction fin two pr tests hq
    (off.mono (fun _ hv => sub (Or.inr (Or.inr hv)))) ψ tr
  exact ⟨x.val.val,mt h.1.mpr nt,sq,h.2⟩

theorem norm_detects (ns : ¬ IsSquare d) (ker : globalNormSubgroup d ≤ χ.ker)
    (ne : χ ≠ 1) (nq : ¬ IsSquare ((ιᵥ q) d)) :
    ∃ x : (Kᵥ q)ˣ, χ (atOnePlace q x) ≠ 1 := by
  obtain ⟨ψ,lc,nt,k⟩ := norm_character ns
  have eq := (globalNormSubgroup.kernel ns nt k).symm.trans
    (globalNormSubgroup.kernel ns ne ker)
  have pos : ∀ a ∈ positiveElements F, ψ ((data F).δ a) = 1 := by
    intro a ha
    apply MonoidHom.mem_ker.mp
    apply k
    exact (le_sup_left : (positiveAtComplex d).map (data F).δ ≤ globalNormSubgroup d)
      ⟨a,fun σ _ => ha σ,rfl⟩
  by_contra! h
  have triv (x : (Kᵥ q)ˣ) : ψ (atOnePlace q x) = 1 := by
    rw [← MonoidHom.mem_ker,eq]
    exact h x
  obtain ⟨b,nb,sq,hb⟩ := square_at_trivial lc pos nt triv
  have s := (PrimeSeries.norm_character_unique ns nb nt k hb).map (ιᵥ q)
  rw [map_mul] at s
  have u := s.div sq
  have nz := (map_ne_zero (ιᵥ q)).mpr (show b ≠ 0 from fun e => nb (e.symm ▸ IsSquare.zero))
  rw [mul_div_cancel_right₀ _ nz] at u
  exact nq u

end
end ACSP.QuadraticForms
