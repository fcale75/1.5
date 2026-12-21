import ACSP.OddChartSplit
import ACSP.FirstBundleFree
import ACSP.OddSliceRigid

/-! # Vanishing of sections on the complement follows from the full variety -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
variable {k P G : Type} [Field k] [AddCommGroup P] [AddCommGroup G]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (inc₁ : P →+ G) (i : Y ⟶ X)
    {L : X.left.Modules} {N : Y.left.Modules}

set_option maxHeartbeats 800000
variable (p : X ⟶ Y) [IsMonHom p] (split : i ≫ p = 𝟙 Y)
    (kill : ∀ x, u (.ofAdd (inc₁ x)) ≫ p = 1)

namespace SliceBundle
variable {u inc₁ i} (S : SliceBundle u inc₁ i L N)
    {o : X.left} {s : X.left ⟶ X.left} (D : Atlas X.left s o)
    {w : Y.left} {v : Y.left ⟶ Y.left} (E : Atlas Y.left v w)
    (ac : affineAcyclic L) [CharP k 2]

open ACSP.Arithmetic.HamiltonSplit Scheme.Modules BundleChain
variable {S p split kill E} {B : BasisAtZero Y.hom N E}
    {D₁ : LocalFunctions.FirstBundle k P}
    (C : S.ChartProduct p split kill E (D₁.functions.value D₁.M) B)
    [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left] [IsCommMonObj X] [IsMonHom i]

include C in
omit [CharP k 2] in
theorem ChartProduct.split_level (line : locallyFreeOne L) (j : OddIndex) :
    ∃ a : bundle N j ⟶ (pushforward p.left).obj (bundle L j),
      chain (slice_section u inc₁ i p split kill 0) a (alongSection (S.atLevel 0 j)) =
        (pushforwardId Y.left).inv.app _ := by
  obtain ⟨y,hy⟩ := D₁.nonzero_at 0
  obtain ⟨a,ha⟩ := C.split_at line 0 y hy
  have e : p.left ≫ times Y j = times X j ≫ p.left := by
    have t : p ≫ (𝟙 Y)^j.n = ((𝟙 X)^j.n) ≫ p := by
      rw [comp_pow,Category.comp_id,pow_comp,Category.id_comp]
    exact congrArg (fun h : X ⟶ Y => h.left) t
  have sq : (sliceAt u inc₁ i 0).left ≫ times X j =
      times Y j ≫ (sliceAt u inc₁ i 0).left :=
    by simpa only [smul_zero] using slice_times u inc₁ i 0 j
  rw [S.atLevel_eq 0 0 j (smul_zero _) sq]
  exact ⟨_,lift_split _ a (S.iso 0) ha e sq⟩

include C in
omit [CharP k 2] in
theorem ChartProduct.no_sections (line : locallyFreeOne L)
    (zero : ∀ j, Subsingleton Γ(bundle L j,⊤)) (j : OddIndex) :
    Subsingleton Γ(bundle N j,⊤) := by
  obtain ⟨a,ha⟩ := C.split_level line j
  exact subsingleton_of_split _ a _ ha (zero j)

end SliceBundle
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
