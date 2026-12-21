import ACSP.SUnitDescent
import ACSP.SUnitSquareOrder
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # The norm on S-units and its finite index -/
namespace ACSP.SquareClasses
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum TwoLines.PrimeGenerator
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    {S : Set (HeightOneSpectrum (𝓞 F))}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

private theorem fg_valuation {A : Type} [CommGroup A] (v : A →* Multiplicative ℤ)
    [Group.FG v.ker] : Group.FG A := by
  obtain ⟨g,gen⟩ := exists_zpow_surjective v.range
  obtain ⟨π,e⟩ := g.property
  let f : v.ker × Multiplicative ℤ →* A :=
    { toFun := fun x => x.1.val * π ^ x.2.toAdd
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [Prod.fst_mul,Prod.snd_mul,Subgroup.coe_mul,toAdd_mul,zpow_add]
        ac_rfl }
  apply Group.fg_of_surjective (f := f)
  intro x
  obtain ⟨n,h⟩ := gen (v.rangeRestrict x)
  have eq : v π ^ n = v x := by rw [e]; exact congrArg Subtype.val h
  have mem : x / π^n ∈ v.ker := by
    rw [MonoidHom.mem_ker,map_div,map_zpow,eq,div_self']
  exact ⟨(⟨_,mem⟩,Multiplicative.ofAdd n),div_mul_cancel _ _⟩

theorem sUnits_fg (fin : S.Finite) : Group.FG (sUnits S) := by
  induction S, fin using Set.Finite.induction_on with
  | empty =>
    have : Group.FG (𝓞 F)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance
    exact Group.fg_of_surjective (f := (emptyUnits (K := F)).toMonoidHom)
      (emptyUnits (K := F)).surjective
  | @insert v S out _ ih =>
    let V := sUnits (insert v S)
    let f := v.valuationOfNeZero.comp V.subtype
    have sub : sUnits S ≤ V := fun _ hx w hw => hx w (fun h => hw (Or.inr h))
    have ker : f.ker = (sUnits S).subgroupOf V := by
      apply le_antisymm
      · intro x hx w hw
        by_cases e : w = v
        · subst w
          exact hx
        exact x.property w (fun h => hw (h.resolve_left e))
      intro x hx
      exact (show x.val ∈ sUnits S from hx) v out
    let e := (MulEquiv.subgroupCongr ker).trans (Subgroup.subgroupOfEquivOfLe sub)
    have : Group.FG f.ker := Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
    exact fg_valuation f

variable [Algebra F L] [IsGalois F L]
local notation "G" => L ≃ₐ[F] L
local notation "tr" g:max => Units.map (RingEquiv.toMonoidHom (AlgEquiv.toRingEquiv g))
local notation "inc" => Units.map (RingHom.toMonoidHom (algebraMap F L))
local notation "N" => Units.map (Algebra.norm F (S := L))

theorem norm_sUnit (unr : UnramifiedAway L S) {x : Lˣ} (hx : x ∈ sUnits (primesAbove L S)) :
    (N) x ∈ sUnits S := by
  apply (sUnits_iff _ _).mpr
  intro v hv
  obtain ⟨w,ew⟩ := above (L := L) v
  have out : w.under (𝓞 F) ∉ S := ew.symm ▸ hv
  have eq : (inc) ((N) x) = ∏ g : G, (tr g) x := by
    apply Units.ext
    rw [Units.coe_prod]
    exact Algebra.norm_eq_prod_automorphisms F x.val
  rw [← ord_under ew (unr w out),eq,ord_eq,map_prod]
  apply Finset.prod_eq_one
  intro g _
  apply (ord_eq _ _).mp
  rw [conjugate_ord]
  apply (sUnits_iff _ _).mp hx
  change (conjugatePrime _ w).under (𝓞 F) ∉ S
  rwa [under_conjugate _ g.commutes]

def sNorm (unr : UnramifiedAway L S) : sUnits (primesAbove L S) →* sUnits S :=
  ((N).comp (sUnits (primesAbove L S)).subtype).codRestrict _ fun x =>
    norm_sUnit unr x.property

theorem sNorm_finite (fin : S.Finite) (unr : UnramifiedAway L S) :
    (sNorm unr).range.FiniteIndex := by
  have := sUnits_fg fin
  have := Subgroup.finiteIndex_range_powMonoidHom_of_fg (sUnits S)
    (Module.finrank_pos (R := F) (M := L)).ne'
  apply Subgroup.finiteIndex_of_le (H := (powMonoidHom (Module.finrank F L) :
    sUnits S →* sUnits S).range)
  rintro _ ⟨a,rfl⟩
  have mem : (inc) a.val ∈ sUnits (primesAbove L S) := by
    apply (sUnits_iff _ _).mpr
    intro w hw
    rw [ord_under rfl (unr w hw)]
    exact (sUnits_iff _ _).mp a.property _ hw
  refine ⟨⟨_,mem⟩,Subtype.ext (Units.ext ?_)⟩
  change Algebra.norm F (algebraMap F L a.val.val) = (a.val ^ Module.finrank F L).val
  rw [Algebra.norm_algebraMap,Units.val_pow_eq_pow_val]

end
end ACSP.SquareClasses
