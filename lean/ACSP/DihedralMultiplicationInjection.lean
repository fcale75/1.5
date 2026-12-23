import ACSP.DihedralCoverDegree

/-! # Pullback by multiplication on a proper integral commutative group -/
namespace ACSP.Inversion.ProjectivePair.Cech.FirstPull
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
set_option maxHeartbeats 1800000
variable {k : Type} [Field k] {r : ℕ} [Fact r.Prime] [CharP k r]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] {n : ℕ}
variable [IsCommMonObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    [IsAlgClosed k] {L M : X.left.Modules}

include r in
theorem multiplication_injective (unit : (n : k) ≠ 0) (free : locallyFreeOne L)
    (e : (Scheme.Modules.pullback ((𝟙 X)^n).left).obj L ≅ M) :
    Function.Injective (induced (Over.w ((𝟙 X)^n)) (alongSection e)) := by
  let f := (𝟙 X)^n
  have : IsMonHom f := power_hom _
  obtain ⟨m,hm⟩ := inverse_integer (r := r) unit
  have := SquareZero.smooth_reduced X
  have : Etale f.left := SquareZero.power_etale X hm
  have := over_proper f
  have := etale_quasi_finite f.left
  have cl : IsClopen (Set.range f.left) :=
    ⟨f.left.isClosedMap.isClosed_range,f.left.isOpenMap.isOpen_range⟩
  have : IsFinite f.left := IsFinite.of_isProper_of_locallyQuasiFinite _
  have : Surjective f.left := ⟨Set.range_eq_univ.mp (cl.eq_univ (Set.range_nonempty _))⟩
  have := finite_point_kernel f
  let _ := Fintype.ofFinite (onPoints f).ker
  let K := (onPoints f).ker
  exact cover_injective (Over.w f) (Translations.of_kernel f K.subtype K.range_subtype)
    (cover_degree (r := r) unit) free e

end
end ACSP.Inversion.ProjectivePair.Cech.FirstPull
