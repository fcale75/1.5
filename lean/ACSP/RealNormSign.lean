import ACSP.RealNarrowMap

/-! # The value of a quadratic norm character on a single negative sign -/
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
open LocalGroups TwoLines

variable {σ : F →+* ℝ} {b : Fˣ}

set_option maxHeartbeats 800000 in
theorem normSign_real (fin : S.Finite) (two : ContainsTwo S)
    (pr : PrincipalAway S) (tests : SquareTests localization S)
    (sign : singleNegative σ b) {χ : NarrowClasses S →* C2} {u : sUnits S}
    (norm : NormSign u χ) :
    χ (QuotientGroup.mk' (narrowSquares S) ((data F).δ b)) = 1 ↔ 0 < σ u.val.val := by
  have pos (x : sUnits S) (hx : 0 < σ x.val.val) : b ∈ positiveAtComplex x.val.val := by
    intro τ h
    exact sign.2 τ (by rintro rfl; exact (not_lt.mpr hx.le) h)
  have mem (x : sUnits S) (hx : 0 < σ x.val.val) : (data F).δ b ∈ globalNormSubgroup x.val.val :=
    (le_sup_left : (positiveAtComplex _).map (data F).δ ≤ globalNormSubgroup x.val.val)
      ⟨b,pos x hx,rfl⟩
  refine ⟨fun trivial => ?_,fun hx => norm.2 (mem u hx)⟩
  have trivial_on (ψ : NarrowClasses S →* C2)
      (h : ψ (QuotientGroup.mk' (narrowSquares S) ((data F).δ b)) = 1) :
      (realNarrow S b).range ≤ ψ.ker := by
    rintro _ ⟨t,rfl⟩
    change ψ (if t = 1 then 1 else QuotientGroup.mk' (narrowSquares S) ((data F).δ b)) = 1
    split
    · exact map_one _
    exact h
  obtain ⟨e,h⟩ := narrow_bijection fin two pr tests
  have := narrowSquares.finite fin
  have : Finite (SUnitClasses S) :=
    Nat.finite_of_card_ne_zero (by rw [unit_classes_order fin]; positivity)
  have size := (narrow_order fin two pr tests).trans (unit_classes_order fin).symm
  have split (a : SUnitClasses S) (ha : a ∈ (unitSign σ S).ker) :
      (realNarrow S b).range ≤ (e a).ker := by
    obtain ⟨x,hx,hψ⟩ := h a
    rw [← hx] at ha
    exact trivial_on _ (hψ.2 (mem x ((embeddingSign_one σ x.val).mp ha)))
  obtain ⟨a,ha,rfl⟩ := dual_restriction (G := NarrowClasses S) (A := SUnitClasses S)
    (L := C2) size (unitSign σ S) (realNarrow S b)
    (realNarrow_injective sign tests) e e.injective split χ (trivial_on χ trivial)
  obtain ⟨x,hx,hψ⟩ := h a
  rw [← hx,hψ.unique norm] at ha
  exact (embeddingSign_one σ u.val).mp ha

theorem norm_character_real {χ : 𝔸ᶠ[F]ˣ →* C2} {d : Fˣ} (ns : ¬ IsSquare d.val)
    (ker : globalNormSubgroup d.val ≤ χ.ker) (ne : χ ≠ 1) (sign : singleNegative σ b) :
    χ ((data F).δ b) = 1 ↔ 0 < σ d.val := by
  obtain ⟨T,sub,fin,two,pr,tests⟩ := sufficient_level (eventually_cofinite.mp (ord_support d))
  have h : d ∈ sUnits T := (sUnits_iff _ _).mpr fun v hv =>
    not_not.mp fun bad => hv (sub bad)
  let u : sUnits T := ⟨d,h⟩
  let ψ := QuotientGroup.lift (narrowSquares T) χ ((narrowSquares.le_norm two u).trans ker)
  have nt : ψ ≠ 1 := fun eq => ne (MonoidHom.ext fun x =>
    DFunLike.congr_fun eq (QuotientGroup.mk' (narrowSquares T) x))
  have norm : NormSign u ψ := ⟨iff_of_false nt ns,ker⟩
  exact normSign_real fin two pr tests sign norm

end
end ACSP.QuadraticForms
