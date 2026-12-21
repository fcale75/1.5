import ACSP.SelmerExtension
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

/-! # Hilbert 90 for S-units when S generates the base class group -/
namespace ACSP.SquareClasses
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum Filter TwoLines.PrimeGenerator
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L] {S : Set (HeightOneSpectrum (𝓞 F))}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Pr" => HeightOneSpectrum (𝓞 L)
local notation "G" => L ≃ₐ[F] L
local notation "tr" g:max => Units.map (RingEquiv.toMonoidHom (AlgEquiv.toRingEquiv g))

theorem transit_under {w q : Pr} (e : w.under (𝓞 F) = q.under (𝓞 F)) :
    ∃ g : G, conjugatePrime g.toRingEquiv w = q := by
  have : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := (Ideal.liesOver_iff _ _).mpr rfl
  have : q.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal :=
    (Ideal.liesOver_iff _ _).mpr (congrArg HeightOneSpectrum.asIdeal e)
  obtain ⟨g,hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (w.under (𝓞 F)).asIdeal
    w.asIdeal q.asIdeal (L ≃ₐ[F] L)
  refine ⟨g⁻¹,HeightOneSpectrum.asIdeal_injective ?_⟩
  rw [← hg,Ideal.pointwise_smul_eq_comap]
  rfl

omit [IsGalois F L] in
theorem descend_orders (pr : PrincipalAway S) (unr : UnramifiedAway L S) (y : Lˣ)
    (fixed : ∀ w q : Pr, w.under (𝓞 F) ∉ S → w.under (𝓞 F) = q.under (𝓞 F) →
      ord w y = ord q y) :
    ∃ a : Fˣ, y / Units.map (algebraMap F L).toMonoidHom a ∈ sUnits (primesAbove L S) := by
  choose w hw using fun v : Pl => above (L := L) v
  have fin : ∀ᶠ v : Pl in cofinite, ord (w v) y = 0 := by
    apply eventually_cofinite.mpr
    apply ((eventually_cofinite.mp (ord_support y)).image (HeightOneSpectrum.under (𝓞 F))).subset
    exact fun v hv => ⟨w v,hv,hw v⟩
  obtain ⟨a,ha⟩ := pr _ fin
  refine ⟨a,(sUnits_iff _ _).mpr fun q out => ?_⟩
  have eq : ord q y = ord q (Units.map (algebraMap F L).toMonoidHom a) := by
    rw [ord_under rfl (unr q out),ha _ out]
    exact fixed q _ out (hw _).symm
  exact (ord_eq _ _).mpr (by rw [map_div,div_eq_one]; exact Multiplicative.toAdd.injective eq)

theorem invariant_orders {g : G} (hg : ∀ σ, σ ∈ Subgroup.zpowers g)
    (y : Lˣ) (unit : y / (tr g) y ∈ sUnits (primesAbove L S))
    (w q : Pr) (out : w.under (𝓞 F) ∉ S) (same : w.under (𝓞 F) = q.under (𝓞 F)) :
    ord w y = ord q y := by
  have first (v : Pr) (h : v.under (𝓞 F) ∉ S) :
      ord v y = ord (conjugatePrime g.toRingEquiv v) y := by
    rw [← conjugate_ord]
    have e := unit v h
    rw [map_div,div_eq_one] at e
    exact congrArg Multiplicative.toAdd e
  obtain ⟨σ,rfl⟩ := transit_under same
  obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp
    ((isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr (hg σ))
  clear same
  rw [← conjugate_ord]
  induction n generalizing w with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ']
    have mul : (tr (g * g^n)) y = (tr g) ((tr (g^n)) y) := rfl
    rw [mul,conjugate_ord]
    refine (first w out).trans (ih _ ?_)
    · rwa [under_conjugate _ g.commutes]

theorem sUnit_hilbert90 [IsCyclic (L ≃ₐ[F] L)] (pr : PrincipalAway S)
    (unr : UnramifiedAway L S) {g : G} (hg : ∀ σ, σ ∈ Subgroup.zpowers g)
    {x : Lˣ} (unit : x ∈ sUnits (primesAbove L S)) (one : Algebra.norm F x.val = 1) :
    ∃ z ∈ sUnits (primesAbove L S), z / (tr g) z = x := by
  obtain ⟨y,hy⟩ := groupCohomology.exists_div_of_norm_eq_one hg one
  have eq : y / (tr g) y = x := Units.ext ((Units.val_div_eq_div_val _ _).trans hy)
  obtain ⟨a,ha⟩ := descend_orders pr unr y (invariant_orders hg y (by rw [eq]; exact unit))
  let b := Units.map (algebraMap F L).toMonoidHom a
  have fix : (tr g) b = b := Units.ext (g.commutes a.val)
  refine ⟨y/b,ha,?_⟩
  rw [map_div,fix,div_div_div_cancel_right,eq]

end
end ACSP.SquareClasses
