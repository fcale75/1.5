import ACSP.QuadraticLevel

/-! # A nontrivial quadratic idele class character determines a quadratic extension -/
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

open TwoLines

theorem sufficient_level (fin : S.Finite) :
    ∃ T : Set Pl, S ⊆ T ∧ T.Finite ∧ ContainsTwo T ∧ PrincipalAway T ∧
      SquareTests localization T := by
  let P := arithmeticPrimes F
  obtain ⟨_,v,_,_⟩ := (P.dense (S := Set.univ) univ_mem).nonempty
  obtain ⟨U,fu,_,test⟩ := P.tests v
  obtain ⟨V,fv,pr⟩ := exists_principal_away (K := F)
  have nz : Ideal.span {(2:𝓞 F)} ≠ 0 := by simp
  refine ⟨_,fun _ h => Or.inl h,fin.union (fu.union (fv.union (Ideal.finite_factors nz))),
    ?_,pr.mono (fun _ h => Or.inr (Or.inr (Or.inl h))),?_⟩
  · intro w out hw
    exact out (Or.inr (Or.inr (Or.inr (Ideal.dvd_iff_le.mpr
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hw))))))
  intro a ha h
  exact test a ha (fun q hq => h q (Or.inr (Or.inl hq)))

theorem quadratic_classification {χ : Ad →* C2} (lc : IsLocallyConstant χ)
    (pos : ∀ a ∈ positiveElements F, χ ((data F).δ a) = 1) (ne : χ ≠ 1) :
    ∃ d : F, ¬ IsSquare d ∧ globalNormSubgroup d = χ.ker ∧
      ∀ b : F, ¬ IsSquare b → globalNormSubgroup b ≤ χ.ker → IsSquare (d*b) := by
  obtain ⟨S,fin,k⟩ := quadratic_level lc pos
  obtain ⟨T,sub,ft,two,pr,tests⟩ := sufficient_level fin
  let ψ := QuotientGroup.lift (narrowSquares T) χ (k T ft sub)
  have nt : ψ ≠ 1 := by
    intro h
    exact ne (MonoidHom.ext fun x => DFunLike.congr_fun h (QuotientGroup.mk' (narrowSquares T) x))
  obtain ⟨_,⟨x,_,hx⟩,_⟩ := narrow_character ft two pr tests ψ
  have ns := mt hx.1.mpr nt
  have ker : globalNormSubgroup x.val.val ≤ χ.ker := hx.2
  exact ⟨_,ns,globalNormSubgroup.kernel ns ne ker,
    fun _ nb kb => PrimeSeries.norm_character_unique ns nb ne ker kb⟩

end
end ACSP.QuadraticForms
