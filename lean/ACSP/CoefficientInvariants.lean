import ACSP.CuspidalWild
import ACSP.UnitZetaEquation

/-! # A single local matrix coefficient bounds the level

A smooth vector has finite orbit under each closed subgroup of the
principal units, even if the whole representation has infinite image.
If the coefficient is constant and nonzero on this orbit, the sum of
the orbit supplies a nonzero fixed vector.
-/
namespace ACSP.ClassSet
open Picard
noncomputable section
variable {D k E : Type} [NormedDivisionRing D] [IsUltrametricDist D] [ProperSpace D]
    [Field k] [CharZero k] [AddCommGroup E] [Module k E]

theorem compact_principal_units (D : Type) [NormedDivisionRing D] [IsUltrametricDist D]
    [ProperSpace D] : IsCompact (principalSubgroup D : Set Dˣ) := by
  have op : IsOpen (principalSubgroup D : Set Dˣ) :=
    isOpen_lt (Units.continuous_val.sub continuous_const).norm continuous_const
  have h := isCompact_closedBall (0:D) 1
  have c := Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (h.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr h))
  apply c.of_isClosed_subset ((principalSubgroup D).isClosed_of_isOpen op)
  intro x hx
  have a : ‖x.val‖ = 1 := small_unit hx
  have b : ‖(x⁻¹).val‖ = 1 := small_unit ((principalSubgroup D).inv_mem hx)
  change x.val ∈ Metric.closedBall (0:D) 1 ∧ (x⁻¹).val ∈ Metric.closedBall (0:D) 1
  simpa only [Metric.mem_closedBall,dist_zero_right] using And.intro a.le b.le

theorem fixed_of_constant_coefficient {τ : Dˣ →* E ≃ₗ[k] E} (smooth : Smooth τ)
    (U : Subgroup Dˣ) (cl : IsClosed (U : Set Dˣ)) (le : U ≤ principalSubgroup D)
    (y : E) (p : E →ₗ[k] k) (ne : p y ≠ 0)
    (same : ∀ u ∈ U, p (τ u y) = p y) :
    ∃ x : E, x ≠ 0 ∧ ∀ u ∈ U, τ u x = x := by
  classical
  have cp := (compact_principal_units D).of_isClosed_subset cl le
  let _ : CompactSpace U := isCompact_iff_compactSpace.mp cp
  have lc : IsLocallyConstant (fun g : U => τ g.val y) :=
    (smooth y).comp_continuous continuous_subtype_val
  let S := lc.range_finite.toFinset
  have mem (b) : b ∈ S ↔ ∃ g : U, τ g.val y = b := lc.range_finite.mem_toFinset
  have nz : (S.card : k) ≠ 0 := Nat.cast_ne_zero.mpr
    (Finset.card_pos.mpr ⟨_,(mem _).mpr ⟨1,rfl⟩⟩).ne'
  refine ⟨∑ b ∈ S, b,?_,?_⟩
  · have all (b) (hb : b ∈ S) : p b = p y := by
      obtain ⟨u,rfl⟩ := (mem b).mp hb
      exact same _ u.property
    intro zero
    have h := congrArg p zero
    rw [map_sum,Finset.sum_congr rfl all,Finset.sum_const,nsmul_eq_mul,map_zero] at h
    exact mul_ne_zero nz ne h
  · intro g hg
    rw [map_sum]
    refine Finset.sum_bij (fun b _ => τ g b) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro b hb
      obtain ⟨u,rfl⟩ := (mem b).mp hb
      exact (mem _).mpr ⟨⟨g*u.val,U.mul_mem hg u.property⟩,by rw [map_mul,LinearEquiv.mul_apply]⟩
    · exact fun _ _ _ _ h => (τ g).injective h
    intro b hb
    obtain ⟨u,rfl⟩ := (mem b).mp hb
    let v : U := ⟨g⁻¹*u.val,U.mul_mem (U.inv_mem hg) u.property⟩
    refine ⟨_,(mem _).mpr ⟨v,rfl⟩,?_⟩
    rw [← LinearEquiv.mul_apply,← map_mul,show g*v.val = u.val from mul_inv_cancel_left _ _]

end
end ACSP.ClassSet

namespace ACSP.OddDivision
open NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel ClassSet Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] [StarRing D] [Algebra (v.adicCompletion F) D]
    [IsUltrametricDist D] [ProperSpace D] (C : QuaternionModel (v.adicCompletion F) D)
    (norm : ∀ x, ‖x‖ = C.absolute x)
    {k E : Type} [Field k] [CharZero k] [AddCommGroup E] [Module k E]
    {τ : Dˣ →* E ≃ₗ[k] E} (sm : Smooth τ)

include norm sm in
theorem UnitEquation.invariant {s : ℕ} {x : E} {l : E →ₗ[k] k} (nz : l x ≠ 0)
    (eq : UnitEquation C s (fun g => l (τ g x)))
    (U : Subgroup Dˣ) (cl : IsClosed (U : Set Dˣ)) (le : U ≤ principalSubgroup D)
    (depth : ∀ u ∈ U, Valued.v (C.nrd (u.val - 1)) < WithZero.exp (-(s : ℤ))) :
    ∃ y : E, y ≠ 0 ∧ ∀ g ∈ U, τ g y = y := by
  apply fixed_of_constant_coefficient sm U cl le x l nz
  intro d hd
  have unit : localUnit C d := by
    unfold localUnit
    rw [← Valued.toNormedField.norm_eq_one_iff,← Real.sq_sqrt (norm_nonneg _),
        ← absolute,← norm,small_unit (le hd),one_pow]
  have h := eq.fixed C unit (depth d hd)
  rwa [map_one] at h

include norm sm in
theorem ZetaEquation.tame_fixed {m : ℕ} {x : E} {l : E →ₗ[k] k} (nz : l x ≠ 0)
    (dim : m ≤ 2) (eq : ZetaEquation C m 0 (fun g => l (τ g x))) :
    ∃ y : E, y ≠ 0 ∧ ∀ g ∈ principalUnits D, τ g y = y := by
  apply UnitEquation.invariant C norm sm nz (eq.unit C norm dim) (principalSubgroup D)
    (compact_principal_units D).isClosed le_rfl
  intro u hu
  rw [Nat.cast_zero,neg_zero,WithZero.exp_zero,← Valued.toNormedField.norm_lt_one_iff,
    ← Real.sq_sqrt (norm_nonneg _),← absolute,← norm]
  exact pow_lt_one₀ (norm_nonneg _) hu (by decide)

end
end ACSP.OddDivision
