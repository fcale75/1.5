import ACSP.SUnitFixed

/-! # Norm and difference after adjoining the trivial summand -/
namespace ACSP.SquareClasses
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum Herbrand
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L] {S : Set (HeightOneSpectrum (𝓞 F))}
local notation "G" => L ≃ₐ[F] L
local notation "T" => primesAbove L S
local notation "Z" => Multiplicative ℤ

def augNorm (unr : UnramifiedAway L S) : Augmented (T) →* Augmented (T) :=
  (normEnd unr).prodMap (powMonoidHom (Module.finrank F L))

def augDiff (S : Set (HeightOneSpectrum (𝓞 F))) (g : G) :
    Augmented (primesAbove L S) →* Augmented (primesAbove L S) :=
  (sDifference S g).prodMap (1 : Z →* Z)

theorem augNorm_prod (unr : UnramifiedAway L S) (a : Augmented (T)) :
    augNorm unr a = ∏ g : G, augmentedAction S g a := by
  apply Prod.ext
  · let f : Augmented (T) →* Lˣ := (sUnits (T)).subtype.comp (MonoidHom.fst _ _)
    apply Subtype.ext
    change f (augNorm unr a) = f _
    rw [map_prod]
    apply Units.ext
    rw [Units.coe_prod]
    exact Algebra.norm_eq_prod_automorphisms F a.1.val.val
  change a.2 ^ Module.finrank F L = MonoidHom.snd _ _ (∏ g : G, augmentedAction S g a)
  rw [map_prod]
  change a.2 ^ Module.finrank F L = ∏ _g : G, a.2
  rw [Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank]

omit [IsGalois F L] [NumberField F] in
theorem augDiff_div (g : G) (a : Augmented (T)) :
    augDiff S g a = a / augmentedAction S g a :=
  Prod.ext rfl (div_self' a.2).symm

theorem augNorm_zero (unr : UnramifiedAway L S) {g : G} (gen : ∀ a, a ∈ Subgroup.zpowers g) :
    (augNorm unr).range ≤ (augDiff S g).ker := by
  rw [augNorm,augDiff,MonoidHom.range_prodMap,MonoidHom.ker_prodMap,sFixed unr gen]
  rintro x ⟨⟨a,ha⟩,_⟩
  exact ⟨⟨sNorm unr a,ha⟩,rfl⟩

theorem augDiff_zero (unr : UnramifiedAway L S) (g : G) :
    (augDiff S g).range ≤ (augNorm unr).ker := by
  rw [augNorm,augDiff,MonoidHom.range_prodMap,MonoidHom.ker_prodMap,normEnd_ker]
  rintro x ⟨ha,⟨b,hb⟩⟩
  have e : x.2 = 1 := hb.symm
  exact ⟨difference_ker unr g ha,e.symm ▸ Subgroup.one_mem _⟩

theorem augNorm_order (unr : UnramifiedAway L S) {g : G} (gen : ∀ a, a ∈ Subgroup.zpowers g) :
    order (augNorm unr) (augDiff S g) = (sNorm unr).range.index * Module.finrank F L := by
  rw [augNorm,augDiff,trivial_zero,normEnd_order unr gen]

theorem augDiff_order (unr : UnramifiedAway L S) (g : G) :
    order (augDiff S g) (augNorm unr) = (sDifference S g).range.relIndex (sNorm unr).ker := by
  rw [augNorm,augDiff,trivial_one _ _ (Module.finrank_pos (R := F) (M := L)).ne',
    order,normEnd_ker]

end
end ACSP.SquareClasses
