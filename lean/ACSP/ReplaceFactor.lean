import ACSP.DivisionLevel

/-! # Replacing one local factor of an open subgroup -/
namespace ACSP.Detection.Factor
open ClassSet
open scoped Pointwise
noncomputable section
variable {L A D : Type} [Group L] [Group A] [NormedDivisionRing D]
    (v : Factor L A)

/-- Omit the component indexed by v. -/
def outside : A →* A where
  toFun a := a * (v.incl (v.proj a))⁻¹
  map_one' := by simp
  map_mul' x y := by
    have c := (v.apart (v.proj x) (y * (v.incl (v.proj y))⁻¹)
      (by rw [map_mul,map_inv,v.left,mul_inv_cancel])).inv_left
    rw [map_mul,map_mul,mul_inv_rev,mul_assoc,← mul_assoc y,
      mul_assoc x,c.eq]

theorem outside_incl (x : L) : v.outside (v.incl x) = 1 := by
  change v.incl x * (v.incl (v.proj (v.incl x)))⁻¹ = 1
  rw [v.left,mul_inv_cancel]

theorem outside_eq {a : A} (h : v.proj a = 1) : v.outside a = a := by
  change a * (v.incl (v.proj a))⁻¹ = a
  rw [h,map_one,inv_one,mul_one]

variable [TopologicalSpace L] [TopologicalSpace A] [IsTopologicalGroup A]
    (inc : Continuous v.incl) (pr : Continuous v.proj)
    (K : OpenSubgroup L) (V : OpenSubgroup A)

def replaceFactor (inc : Continuous v.incl) (pr : Continuous v.proj) : OpenSubgroup A :=
  OpenSubgroup.comap v.proj pr K ⊓
    OpenSubgroup.comap v.outside (continuous_id.mul (inc.comp pr).inv) V

include inc pr

theorem mem_replace {a : A} : a ∈ v.replaceFactor K V inc pr ↔
    v.proj a ∈ K ∧ v.outside a ∈ V := Iff.rfl

theorem incl_replace (x : L) : v.incl x ∈ v.replaceFactor K V inc pr ↔ x ∈ K := by
  rw [v.mem_replace inc pr,v.left,v.outside_incl]
  exact and_iff_left V.one_mem

theorem other_replace {a : A} (h : v.proj a = 1) :
    a ∈ v.replaceFactor K V inc pr ↔ a ∈ V := by
  rw [v.mem_replace inc pr,v.outside_eq h,h]
  exact and_iff_right K.one_mem

theorem compact_replace (ck : IsCompact (K : Set L)) (cv : IsCompact (V : Set A)) :
    IsCompact (v.replaceFactor K V inc pr : Set A) := by
  apply (cv.mul (ck.image inc)).of_isClosed_subset (OpenSubgroup.isClosed _)
  intro x hx
  obtain ⟨h,k⟩ := (v.mem_replace inc pr K V).mp hx
  exact ⟨_,k,_,⟨_,h,rfl⟩,inv_mul_cancel_right _ _⟩

theorem division_replace (w : Factor Dˣ A) (vw : ∀ x, v.proj (w.incl x) = 1)
    (wv : ∀ y, w.proj (v.incl y) = 1) (div : DivisionLevel w V.toSubgroup) :
    DivisionLevel w (v.replaceFactor K V inc pr).toSubgroup := by
  constructor
  · intro x hx
    have h := (v.mem_replace inc pr K V).mp hx
    have t := div.factor _ h.2
    have eq : w.proj (v.outside x) = w.proj x := by
      change w.proj (x * (v.incl (v.proj x))⁻¹) = _
      rw [map_mul,map_inv,wv,inv_one,mul_one]
    rw [eq] at t
    exact (v.other_replace inc pr K V (vw _)).mpr t
  obtain ⟨b,h⟩ := div.ball
  exact ⟨b,fun x => (v.other_replace inc pr K V (vw x)).trans (h x)⟩

end
end ACSP.Detection.Factor
