import ACSP.OddComplementSections

/-! # Surjective restriction on ordinary and ideal cohomology -/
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

variable (line : locallyFreeOne L) (van : ∀ j, affineAcyclic (bundle L j))

include C line van in
theorem ChartProduct.surjective (j : OddIndex) :
    Function.Surjective (S.restrict D E j 0) := by
  obtain ⟨a,ha⟩ := C.split_level line j
  intro z
  refine ⟨pullFirstOver (Over.w p) E D (van j) a z,?_⟩
  refine (pullFirstOver_comp E D E (Over.w p) (Over.w (sliceAt u inc₁ i 0))
    (Category.id_comp Y.hom) (slice_section u inc₁ i p split kill 0)
    (van j) (S.levels j) a (alongSection (S.atLevel 0 j)) z).trans ?_
  unfold chain at ha
  rw [ha,pullFirstOver_identity,Iso.inv_hom_id_app]
  exact firstMap_identity Y.hom E _ z

include C line in
theorem ChartProduct.onto_limit : Function.Surjective (S.atOrigin D E van) := by
  classical
  intro x
  obtain ⟨j,z,rfl⟩ := Module.DirectLimit.exists_of x
  obtain ⟨a,rfl⟩ := C.surjective D line van j z
  exact ⟨inc D L van j a,S.atOrigin_inc D E van j a⟩

variable (A : OriginData D L) (T : OriginData E N)
    (R : S.RigidAtZero D E A T)

include C line in
theorem ChartProduct.onto_ideal : Function.Surjective (S.idealLimit D E van A T R) := by
  intro y
  obtain ⟨z,hz⟩ := C.onto_limit D line van ((T.tower S.levels).project y)
  obtain ⟨x,rfl⟩ := (A.tower van).project_surjective z
  have he : y - S.idealLimit D E van A T R x ∈ (T.tower S.levels).project.ker := by
    rw [LinearMap.mem_ker,map_sub,S.ideal_forget,hz,sub_self]
  rw [(T.tower S.levels).exact_limit] at he
  obtain ⟨c,hc⟩ := he
  exact ⟨(A.tower van).point c + x, by rw [map_add,S.ideal_constant,hc,sub_add_cancel]⟩

end SliceBundle
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
