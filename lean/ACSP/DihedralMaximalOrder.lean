import ACSP.DihedralTraceDual

/-! # Existence of a maximal order containing the auxiliary integer -/
namespace ACSP.Hermitian.Orders
open Module Submodule
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]

def MaximalOrder (T : Subalgebra ℤ D) : Prop :=
  IsOrder T ∧ ∀ R : Subalgebra ℤ D, IsOrder R → T ≤ R → R ≤ T

variable (B : QuaternionModel ℚ D)

include B in
theorem overorder {S : Subalgebra ℤ D} (ord : IsOrder S) :
    ∃ T : Subalgebra ℤ D, MaximalOrder T ∧ S ≤ T := by
  obtain ⟨k,b,gen⟩ := Submodule.fg_iff_exists_fin_generating_family.mp ord.1
  let : CharZero D := (RingHom.charZero_iff (algebraMap ℚ D).injective).mp inferInstance
  let L := dual b
  have noeth := isNoetherian_of_fg_of_noetherian L (dual_finite b gen ord.2)
  let image (T : Subalgebra ℤ D) := T.toSubmodule.comap L.subtype
  let family := {M : Submodule ℤ L | ∃ T : Subalgebra ℤ D, IsOrder T ∧ S ≤ T ∧ image T = M}
  obtain ⟨_,⟨T,hT,st,rfl⟩,maximal⟩ := set_has_maximal_iff_noetherian.mpr noeth family
    ⟨image S,S,ord,le_rfl,rfl⟩
  refine ⟨T,⟨hT,?_⟩,st⟩
  intro R hR tr
  have sr := st.trans tr
  have le : image T ≤ image R := Submodule.comap_mono (show T.toSubmodule ≤ R.toSubmodule from tr)
  have rt : image R ≤ image T := (le.eq_or_lt.resolve_right (maximal _ ⟨R,hR,sr,rfl⟩)).ge
  intro x hx
  have xl : x ∈ L := dual_bound b gen B hR.1 sr hx
  exact rt (show (⟨x,xl⟩ : L) ∈ image R from hx)

include B in
theorem maximal_containing {u : D} {n : ℕ} (sq : u*u = -(n : D)) :
    ∃ T : Subalgebra ℤ D, MaximalOrder T ∧ u ∈ T := by
  have dim := Trace.quaternion_rank (B := B)
  have : FiniteDimensional ℚ D := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨S,h,hu⟩ := initial_order (finBasis ℚ D) sq
  obtain ⟨T,ht,le⟩ := overorder B h
  exact ⟨T,ht,le hu⟩

end
end ACSP.Hermitian.Orders
