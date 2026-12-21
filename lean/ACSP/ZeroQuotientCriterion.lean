import ACSP.LargeZeroQuotient

/-! # A characteristic-two criterion for the division-place step

All the operators act on one finite-dimensional space. The quotient
test uses only ordinary zero eigenvectors, even for an infinite family
of commuting operators. -/
namespace ACSP.OddDivision
open Module ClassSet Picard Weil
noncomputable section
variable {k V Q : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (T : Q → End k V)

variable {G : Type} [Group G] (π : G →* V ≃ₗ[k] V)
    (comm : ∀ q r, Commute (T q) (T r))
    (act : ∀ q g z, T q (π g z) = π g (T q z))


include act in
omit [FiniteDimensional k V] in
theorem joint_zero_cyclic {x : V} (hx : ∀ q, T q x = 0)
    (q : Q) : cyclic π x ≤ (T q).ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  exact LinearMap.mem_ker.mpr (by rw [act,hx,map_zero])

include act in
omit [FiniteDimensional k V] in
theorem quotient_fixed_of_joint_zero {d : G}
    (fix : ∀ z : V, (∀ q, T q z = 0) → π d z = z)
    {x : V} (hx : ∀ q, T q x = 0) (S : SimpleQuotient π x) : S.σ d = 1 := by
  apply LinearEquiv.ext
  intro y
  obtain ⟨z,rfl⟩ := S.N.mkQ_surjective y
  rw [S.act]
  exact congrArg S.N.mkQ (show (⟨π d z.val,_⟩ : cyclic π x) = z from
    Subtype.ext (fix z.val (fun q => LinearMap.mem_ker.mp (joint_zero_cyclic T π act hx q z.property))))

end
end ACSP.OddDivision

namespace ACSP.OddDivision
open NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel
open ClassSet Module Weil Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {D : Type} [NormedDivisionRing D] [IsUltrametricDist D] [ProperSpace D]
    {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    [StarRing D] [Algebra (v.adicCompletion F) D] (B : QuaternionModel (v.adicCompletion F) D)
    (norm : ∀ x, ‖x‖ = B.absolute x)
    {Q k V : Type} [Field k] [IsAlgClosed k] [CharP k 2]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (T : Q → End k V) (π : Dˣ →* V ≃ₗ[k] V)

include norm in
theorem zero_quotient_criterion
    (comm : ∀ q r, Commute (T q) (T r))
    (act : ∀ q g z, T q (π g z) = π g (T q z))
    (sm : Smooth π) {p : ℕ} (odd : Odd p) (small : ‖(p:D)‖ < 1) :
    smallZeroQuotients T π ↔
      ∀ x : V, (∀ q, T q (T q x) = 0) →
        ∀ d ∈ principalUnits D, B.normUnits d = 1 → π d x = x := by
  refine ⟨fun bound _ sq => fixed_of_small_zero_quotients T B π comm act sm odd small bound sq,?_⟩
  intro fix x hx S
  apply (dimension_iff_mod_two B norm (S.smooth sm) S.irreducible odd small).mpr
  intro d hd one
  exact quotient_fixed_of_joint_zero T π act
    (fun z hz => fix z (fun q => by rw [hz,map_zero]) d hd one) hx S

end
end ACSP.OddDivision
