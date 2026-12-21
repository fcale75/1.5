import ACSP.SUnitFamily
import ACSP.HerbrandTrivial

/-! # Fixed S-units and the intrinsic norm on S-units -/
namespace ACSP.SquareClasses
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum Herbrand
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L] {S : Set (HeightOneSpectrum (𝓞 F))}
local notation "G" => L ≃ₐ[F] L
local notation "T" => primesAbove L S
local notation "inc" => Units.map (RingHom.toMonoidHom (algebraMap F L))

def sInclude (unr : UnramifiedAway L S) : sUnits S →* sUnits (T) :=
  ((inc).comp (sUnits S).subtype).codRestrict _ fun a => by
    apply (sUnits_iff _ _).mpr
    intro w hw
    change ord w ((inc) a.val) = 0
    rw [ord_under rfl (unr w hw)]
    exact (sUnits_iff _ _).mp a.property _ hw

omit [IsGalois F L] in
theorem sInclude_inj (unr : UnramifiedAway L S) : Function.Injective (sInclude unr) :=
  fun _ _ h => Subtype.ext (Units.map_injective (f := (algebraMap F L).toMonoidHom)
    (algebraMap F L).injective (congrArg (fun a : sUnits (T) => a.val) h))

theorem sFixed (unr : UnramifiedAway L S) {g : G} (gen : ∀ a, a ∈ Subgroup.zpowers g) :
    (sDifference S g).ker = (sInclude unr).range := by
  ext x
  have mem : x ∈ (sDifference S g).ker ↔ g x.val.val = x.val.val := by
    rw [MonoidHom.mem_ker,sDifference,MonoidHom.div_apply,div_eq_one,eq_comm]
    exact Subtype.ext_iff.trans Units.ext_iff
  rw [mem]
  constructor
  · intro hx
    have all (a : G) : a x.val.val = x.val.val := by
      obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp
        ((isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr (gen a))
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ']
        exact (congrArg g ih).trans hx
    obtain ⟨b,hb⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := F) _).mpr all
    have ne : b ≠ 0 := fun h => x.val.ne_zero (hb.symm.trans (h ▸ map_zero _))
    let y := Units.mk0 b ne
    have e : (inc) y = x.val := Units.ext hb
    have good : y ∈ sUnits S := by
      apply (sUnits_iff _ _).mpr
      intro v hv
      obtain ⟨w,hw⟩ := above (L := L) v
      have out : w.under (𝓞 F) ∉ S := hw.symm ▸ hv
      rw [← ord_under hw (unr w out),e]
      exact (sUnits_iff _ _).mp x.property w out
    exact ⟨⟨y,good⟩,Subtype.ext e⟩
  rintro ⟨a,rfl⟩
  exact g.commutes a.val.val

def normEnd (unr : UnramifiedAway L S) : sUnits (T) →* sUnits (T) :=
  (sInclude unr).comp (sNorm unr)

theorem normEnd_ker (unr : UnramifiedAway L S) : (normEnd unr).ker = (sNorm unr).ker := by
  ext x
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,normEnd,MonoidHom.comp_apply,
    ← map_one (sInclude unr),(sInclude_inj unr).eq_iff]

theorem normEnd_order (unr : UnramifiedAway L S) {g : G} (gen : ∀ a, a ∈ Subgroup.zpowers g) :
    order (normEnd unr) (sDifference S g) = (sNorm unr).range.index := by
  rw [order,normEnd,← MonoidHom.map_range,sFixed unr gen,← Subgroup.map_top (sInclude unr),
    Subgroup.relIndex_map_map_of_injective _ _ (sInclude_inj unr),Subgroup.relIndex_top_right]

end
end ACSP.SquareClasses
