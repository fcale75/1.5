import ACSP.UnitLogSigns
import ACSP.HerbrandFamilies

/-! # The orbits of the finite and infinite places in a Galois extension -/
namespace ACSP.SquareClasses
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum Herbrand TwoLines.PrimeGenerator MulAction
open scoped Classical
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (S : Set (HeightOneSpectrum (𝓞 F)))
local notation "G" => L ≃ₐ[F] L
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Pr" => HeightOneSpectrum (𝓞 L)
local notation "T" => primesAbove L S

@[instance_reducible] def primeAction (L : Type) [Field L] [Algebra F L] :
    MulAction (L ≃ₐ[F] L) (primesAbove L S) where
  smul g w := ⟨conjugatePrime g.symm.toRingEquiv w.val,by
    change (conjugatePrime _ w.val).under (𝓞 F) ∈ S
    rw [under_conjugate g.symm.toRingEquiv (F := F) g.symm.commutes]
    exact w.property⟩
  one_smul w := Subtype.ext (asIdeal_injective (by ext x; rfl))
  mul_smul g h w := Subtype.ext (asIdeal_injective (by ext x; rfl))

attribute [local instance] primeAction sumAction

def underPrime (L : Type) [Field L] [Algebra F L] : primesAbove L S → S :=
  fun w => ⟨w.val.under (𝓞 F),w.property⟩

variable [IsGalois F L]
theorem orbit_under (a b : T) :
    underPrime S L a = underPrime S L b ↔ ∃ g : G, g • a = b := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := transit_under (w := a.val) (q := b.val)
      (F := F) (congrArg Subtype.val h)
    exact ⟨g⁻¹,Subtype.ext hg⟩
  rintro ⟨g,rfl⟩
  exact Subtype.ext (under_conjugate _ g.symm.commutes a.val).symm

def orbitAbove (a : T) :
    MulAction.orbit (L ≃ₐ[F] L) a ≃ {w : Pr // w.under (𝓞 F) = a.val.under (𝓞 F)} where
  toFun w := ⟨w.val.val,congrArg Subtype.val ((orbit_under S a w.val).mpr w.property).symm⟩
  invFun w :=
    let b : T := ⟨w.val,show w.val.under (𝓞 F) ∈ S by rw [w.property]; exact a.property⟩
    ⟨b,(orbit_under S _ _).mp (Subtype.ext w.property.symm)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem finite_fibers :
    Fibers (L ≃ₐ[F] L) (underPrime S L) (fun v => placeDegree L v.val) := by
  refine ⟨?_,orbit_under S,?_⟩
  · intro v
    obtain ⟨w,hw⟩ := above (L := L) v.val
    exact ⟨⟨w,show w.under (𝓞 F) ∈ S by rw [hw]; exact v.property⟩,Subtype.ext hw⟩
  intro a
  let v := a.val.under (𝓞 F)
  have orbitSize : Nat.card (orbit (L ≃ₐ[F] L) a) = (v.asIdeal.primesOver (𝓞 L)).ncard :=
    (Nat.card_congr ((orbitAbove S a).trans (PrimeSeries.aboveEquiv v))).trans
      (Nat.card_coe_set_eq _)
  have eq := Nat.card_congr (orbitProdStabilizerEquivGroup (L ≃ₐ[F] L) a)
  rw [Nat.card_prod,orbitSize] at eq
  have pos : (v.asIdeal.primesOver (𝓞 L)).ncard ≠ 0 := by
    intro h
    rw [h,zero_mul] at eq
    exact Nat.card_pos.ne eq
  exact mul_left_cancel₀ pos (eq.trans
    (Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 L) (L ≃ₐ[F] L)).symm)

def underInfinity (F L : Type) [Field F] [Field L] [Algebra F L] :
    InfinitePlace L → InfinitePlace F := fun w => w.comap (algebraMap F L)

omit [NumberField F] [NumberField L] in
theorem infinite_fibers (odd : Odd (Module.finrank F L)) :
    Fibers (L ≃ₐ[F] L) (underInfinity F L) (fun _ => 1) := by
  have := IsUnramifiedAtInfinitePlaces_of_odd_finrank odd
  exact ⟨InfinitePlace.comap_surjective,fun _ _ =>
    InfinitePlace.mem_orbit_iff.symm.trans MulAction.mem_orbit_iff,
    fun w => InfinitePlace.isUnramified_iff_card_stabilizer_eq_one.mp
      (IsUnramifiedAtInfinitePlaces.isUnramified w)⟩

end
end ACSP.SquareClasses
