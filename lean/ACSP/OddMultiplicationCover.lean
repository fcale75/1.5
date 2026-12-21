import ACSP.BundleTransition
import ACSP.RealizedQuotient
import ACSP.OddDenominators
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # The deck group of multiplication by an odd integer

On a proper connected commutative group scheme, once [n] is étale
its image is open and closed. Its kernel is finite and killed by n.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory MonObj
open LocalFrameMap
noncomputable section

variable {k : Type} [Field k] {X : Over (Spec (CommRingCat.of k))} [GrpObj X]

set_option maxHeartbeats 800000

theorem power_hom [IsCommMonObj X] (n : ℕ) : IsMonHom ((𝟙 X)^n) := by
  induction n with
  | zero =>
    rw [pow_zero,CategoryTheory.Hom.one_def]
    infer_instance
  | succ n ih =>
    rw [pow_succ,CategoryTheory.Hom.mul_def]
    infer_instance

theorem multiplication_cover [IsProper X.hom] [ConnectedSpace X.left]
    (et : oddEtale X) (j : OddIndex) :
    IsFinite ((𝟙 X)^j.n).left ∧ Surjective ((𝟙 X)^j.n).left := by
  let f := (𝟙 X)^j.n
  have : Etale f.left := et _ j.odd
  have := over_proper f
  have := etale_quasi_finite f.left
  have cl : IsClopen (Set.range f.left) :=
    ⟨f.left.isClosedMap.isClosed_range,f.left.isOpenMap.isOpen_range⟩
  exact ⟨IsFinite.of_isProper_of_locallyQuasiFinite _,
    ⟨Set.range_eq_univ.mp (cl.eq_univ (Set.range_nonempty _))⟩⟩

theorem odd_point_kernel (j : OddIndex) [IsMonHom ((𝟙 X)^j.n)]
    [Fintype (onPoints ((𝟙 X)^j.n)).ker] :
    Odd (Fintype.card (onPoints ((𝟙 X)^j.n)).ker) := by
  let K := (onPoints ((𝟙 X)^j.n)).ker
  apply Nat.not_even_iff_odd.mp
  intro he
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card (G := K) 2 (even_iff_two_dvd.mp he)
  have kill : z ^ j.n = 1 := by
    apply Subtype.ext
    have e : z.val ≫ (𝟙 X)^j.n = 1 := z.property
    rw [comp_pow,Category.comp_id] at e
    exact e
  have dvd := orderOf_dvd_of_pow_eq_one kill
  rw [hz] at dvd
  exact Nat.not_even_iff_odd.mpr j.odd (even_iff_two_dvd.mpr dvd)

variable [IsCommMonObj X] [IsProper X.hom] [ConnectedSpace X.left] [IsAlgClosed k]
    [CharP k 2] {o : X.left} {s : X.left ⟶ X.left} (D : Atlas X.left s o)
    {L M : X.left.Modules}

theorem odd_power_injective (et : oddEtale X) (j : OddIndex) (free : locallyFreeOne L)
    (e : (Scheme.Modules.pullback ((𝟙 X)^j.n).left).obj L ≅ M) (van : affineAcyclic M) :
    Function.Injective (pullFirstOver (Over.w ((𝟙 X)^j.n)) D D van (alongSection e)) := by
  let f := (𝟙 X)^j.n
  have : IsMonHom f := power_hom _
  have : Etale f.left := et _ j.odd
  obtain ⟨fin,onto⟩ := multiplication_cover et j
  have := finite_point_kernel f
  let _ := Fintype.ofFinite (onPoints f).ker
  let K := (onPoints f).ker
  exact odd_pull_injective D D (Over.w f)
    (Translations.of_kernel f K.subtype K.range_subtype) (odd_point_kernel j) free e van

end
end ACSP.Inversion.ProjectivePair.Cech

