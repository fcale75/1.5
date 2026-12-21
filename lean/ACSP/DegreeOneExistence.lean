import ACSP.QualitativeChebotarev

/-! # Choosing Frobenius with prescribed image at a prime of absolute degree one -/
namespace ACSP.FiniteIdeles
open Topology Filter NumberField IsDedekindDomain
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ω" => AlgebraicClosure F


open Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.AtOdd
open Progression

/-- The rational prime in the auxiliary progression is itself the
absolute norm of the prime constructed downstairs. Thus one can
require residue degree one simultaneously with the Frobenius class. -/
theorem degree_one_image {H : Type} [Group H] [Finite H] (π : Galois F →* H)
    (op : IsOpen (π.ker : Set (Galois F))) (g : Galois F) (S : Set ℕ) (fin : S.Finite) :
    ∃ v : Pl, degreeOne v ∧ below v ∉ S ∧
      ∃ t, IsConj t (frobeniusAt v) ∧ π t = π g := by
  have good := (Counting.unramified_almost (F := F)).and
    (Counting.avoids_almost (F := F) (fin.insert 2))
  obtain ⟨b,bd⟩ := ((mem_cofinite.mp good).image
    (fun v : Pl => v.asIdeal.absNorm)).exists_le
  obtain ⟨p,hp,c,ζ,hζ,E,fd,gen,act,fiber⟩ := cyclic_field π op g
  have : NumberField E := NumberField.of_module_finite F E
  obtain ⟨q,hq,gt,cls,⟨τ⟩⟩ := prime_embedding (irreducible E hζ gen act) c (max b p)
  obtain ⟨v,t,norm,conj,fix⟩ := fixed_at_embedding E τ
  have ne : p ≠ q := (lt_of_le_of_lt (le_max_right _ _) gt).ne
  have gt' : b < v.asIdeal.absNorm := norm.symm ▸ lt_of_le_of_lt (le_max_left _ _) gt
  have h : v.asIdeal.ramificationIdx ℤ = 1 ∧ below v ∉ insert 2 S :=
    of_not_not fun bad => gt'.not_ge (bd _ ⟨v,bad,rfl⟩)
  have deg := (hq.out.pow_eq_iff.mp ((norm_prime v).symm.trans norm)).2
  exact ⟨v,(degree_one_iff v).mpr ⟨h.1,deg,fun e => h.2 (Or.inl e)⟩,
    fun m => h.2 (Or.inr m),t,conj,fiber t fix (power_at_prime norm ne hζ cls conj)⟩

theorem degree_one_dense (F : Type) [Field F] [NumberField F] :
    TwoLines.DegreeOneDense (frobeniusAt (F := F)) {v | degreeOne v} below := by
  intro S fin g
  apply mem_closure_iff.mpr
  intro V op hg
  have near : (1 : Galois F) ∈ (fun x => g*x) ⁻¹' V := by
    change g*1 ∈ V
    rwa [mul_one]
  obtain ⟨N,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (op.preimage (continuous_const.mul continuous_id)) near
  let M := N.toOpenSubgroup.toSubgroup
  have : M.Normal := N.isNormal'
  have : Finite (Galois F ⧸ M) := M.quotient_finite_of_isOpen N.toOpenSubgroup.isOpen
  obtain ⟨v,hv,out,t,conj,e⟩ := degree_one_image (QuotientGroup.mk' M)
    (by rw [QuotientGroup.ker_mk']; exact N.toOpenSubgroup.isOpen) g S fin
  have hit : g * (g⁻¹*t) ∈ V := sub ((QuotientGroup.eq.mp e.symm) : g⁻¹*t ∈ M)
  rw [mul_inv_cancel_left] at hit
  exact ⟨t,hit,v,hv,out,conj⟩

end
end ACSP.FiniteIdeles
