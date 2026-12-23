import ACSP.DihedralOriginCohomology

/-! # A basis of H¹ of the structure sheaf from the boundary at the origin -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000
variable {k : Type} [Field k]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
open FirstPull SectionDivisor ACSP.Arithmetic.HamiltonSplit.TateQuotient.CurveMap
variable {E : Over (Spec (CommRingCat.of k))} [GrpObj E] [IsCommMonObj E]
    [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left] [IsAlgClosed k]
    {D : AbelianInvariants k} (law : AbelianLaws D) (one : D.dim E = 1)
    {A : Type} [AddCommGroup A] (P : PicardSystem E.left A) {a : A}
    (principal : D.principal (X := E) (P.rep a))
    (sep : Function.Injective fun x => P.pullClass P (rightTranslate x).left a)
variable {s : Sections E.hom (P.rep a) ⊤}
    (cut : CutsOut (L := P.rep a) s (identityPoint E))
include law one cut
include principal sep

theorem origin_eval_zero (w : Sections E.hom (P.rep a) ⊤) :
    P.evalSections (identityPoint_over E) a w = 0 := by
  have dim := origin_sections law one P principal sep cut
  obtain ⟨c,rfl⟩ := (finrank_eq_one_iff_of_nonzero' s (origin_nonzero law one P cut)).mp dim w
  have zero : onSections E.hom (P.evaluate (identityPoint_over E) a) ⊤ s = 0 :=
    (along_zero (P.fiberFrame (identityPoint_over E) a) s).mpr
      ((cut _ _).mpr ⟨𝟙 _,Category.id_comp _⟩)
  rw [map_smul,evalSections,LinearMap.comp_apply,zero,map_zero,smul_zero]

theorem boundary_bijective :
    Function.Bijective (P.atBoundary (identityPoint_over E) a) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have m := LinearMap.mem_ker.mpr hv
    rw [P.exact_value] at m
    obtain ⟨w,rfl⟩ := m
    exact origin_eval_zero law one P principal sep cut w
  intro w
  have v := origin_vanishing law one P principal sep cut
  have t := (forgetGroup E.hom (P.rep a) 1).subsingleton_congr.mpr v
  have m : w ∈ (P.forgetPoint (identityPoint_over E) a).ker := by
    apply LinearMap.mem_ker.mpr
    apply (identify E.hom (P.rep a)).injective
    exact t.elim _ _
  rw [P.exact_forget] at m
  exact m

def genusBasis : k ≃ₗ[k] functionsSpace E := by
  let e : functions E.left ≅ P.vanishing (identityPoint_over E) a :=
    kernelIso cut (P.fiberFrame (identityPoint_over E) a) (P.line a)
      (origin_not_dominant law one)
  let b := LinearEquiv.ofBijective _ (boundary_bijective law one P principal sep cut)
  exact ((b.trans (identify E.hom _)).trans (cohomologyIso E.hom 1 e.symm)).trans
    (identify E.hom _).symm

end
end ACSP.Arithmetic.Dihedral
