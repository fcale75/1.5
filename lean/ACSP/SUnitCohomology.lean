import ACSP.SUnitNorm

/-! # The two orders in the Herbrand quotient of S-units -/
namespace ACSP.SquareClasses
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum TwoLines.PrimeGenerator
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L] {S : Set (HeightOneSpectrum (𝓞 F))}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "G" => L ≃ₐ[F] L
local notation "tr" g:max => Units.map (RingEquiv.toMonoidHom (AlgEquiv.toRingEquiv g))

omit [NumberField F] [IsGalois F L] in
theorem sUnit_conjugate (g : G) (x : sUnits (primesAbove L S)) :
    (tr g) x.val ∈ sUnits (primesAbove L S) := by
  apply (sUnits_iff _ _).mpr
  intro w hw
  rw [conjugate_ord]
  apply (sUnits_iff _ _).mp x.property
  change (conjugatePrime _ w).under (𝓞 F) ∉ S
  rwa [under_conjugate _ g.commutes]

def sDifference (S : Set (HeightOneSpectrum (𝓞 F))) (g : L ≃ₐ[F] L) :
    sUnits (primesAbove L S) →* sUnits (primesAbove L S) :=
  MonoidHom.id _ / ((tr g).comp (sUnits (primesAbove L S)).subtype).codRestrict _
    (sUnit_conjugate g)

theorem difference_ker (unr : UnramifiedAway L S) (g : G) :
    (sDifference S g).range ≤ (sNorm unr).ker := by
  rintro _ ⟨a,rfl⟩
  apply MonoidHom.mem_ker.mpr
  apply Subtype.ext
  apply Units.ext
  change Algebra.norm F (a.val / (tr g) a.val).val = 1
  rw [Units.val_div_eq_div_val,div_eq_mul_inv,map_mul,Algebra.norm_inv,← div_eq_mul_inv]
  change Algebra.norm F a.val.val / Algebra.norm F (g a.val.val) = 1
  rw [Algebra.norm_eq_of_algEquiv,div_self (Algebra.norm_ne_zero_iff.mpr a.val.ne_zero)]

variable [IsCyclic (L ≃ₐ[F] L)]
theorem sUnit_exact (pr : PrincipalAway S) (unr : UnramifiedAway L S)
    {g : G} (hg : ∀ σ, σ ∈ Subgroup.zpowers g) :
    (sDifference S g).range = (sNorm unr).ker := by
  apply le_antisymm (difference_ker unr g)
  intro x hx
  have one : Algebra.norm F x.val.val = 1 :=
    congrArg (fun a : sUnits S => a.val.val) (MonoidHom.mem_ker.mp hx)
  obtain ⟨z,hz,e⟩ := sUnit_hilbert90 pr unr hg x.property one
  exact ⟨⟨z,hz⟩,Subtype.ext e⟩

def placeDegree (L : Type) [Field L] [Algebra F L] (v : Pl) : ℕ :=
  v.asIdeal.ramificationIdxIn (𝓞 L) * v.asIdeal.inertiaDegIn (𝓞 L)

omit [IsCyclic (L ≃ₐ[F] L)] in
theorem placeDegree_dvd (v : Pl) : placeDegree L v ∣ Module.finrank F L := by
  rw [← IsGalois.card_aut_eq_finrank,← Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    v.asIdeal (𝓞 L) (L ≃ₐ[F] L)]
  exact dvd_mul_left _ _

/-- The S-unit Herbrand quotient formula with no infinite-place factors.
This is the case needed for extensions of odd degree. -/
def SUnitFormula {S : Finset (HeightOneSpectrum (𝓞 F))}
    (unr : UnramifiedAway L (S : Set Pl)) : Prop :=
  ∀ g : G, (∀ σ, σ ∈ Subgroup.zpowers g) →
    (sNorm unr).range.index * Module.finrank F L =
      ((sDifference (S : Set Pl) g).range.relIndex (sNorm unr).ker) *
        ∏ v : ↥S, placeDegree L v.val

theorem sUnit_norm_order {S : Finset (HeightOneSpectrum (𝓞 F))}
    (pr : PrincipalAway (S : Set Pl)) (unr : UnramifiedAway L (S : Set Pl))
    (formula : SUnitFormula unr) :
    (sNorm unr).range.index * Module.finrank F L = ∏ v : ↥S, placeDegree L v.val := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (L ≃ₐ[F] L))
  rw [formula g hg,sUnit_exact pr unr hg,Subgroup.relIndex_self,one_mul]

end
end ACSP.SquareClasses
