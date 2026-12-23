import ACSP.DihedralOriginEuler

/-! # The section cutting out zero spans the global sections, and H¹ of the bundle vanishes -/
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

omit [IsAlgClosed k] in
theorem origin_nonzero : s ≠ 0 := by
  intro hs
  have zero : (LocalFrameMap.pull (𝟙 E.left) (P.rep a)).app ⊤ s = 0 := by
    rw [hs]
    exact map_zero _
  obtain ⟨u,hu⟩ := (cut _ (𝟙 E.left)).mp zero
  have : IsDominant (u ≫ identityPoint E) := by rw [hu]; infer_instance
  exact origin_not_dominant law one (IsDominant.of_comp u _)

include principal sep

theorem origin_vanishing : Subsingleton (sheafCohomology (P.rep a) 1) := by
  by_contra h
  have := not_subsingleton_iff_nontrivial.mp h
  have nz : Nontrivial (sheafGroup E.hom (P.rep a) 1) :=
    (forgetGroup E.hom (P.rep a) 1).nontrivial
  have ne : coherentEuler E.hom (D.dim E) (P.rep a) ≠ 0 := by
    intro he
    have c := principal_euler law one P principal sep
    rw [he] at c
    norm_num at c
  have v := first_concentration P (law.index E) principal a ne nz 0 Nat.zero_ne_one
  let e := pushforwardZero (𝟙 E.left) (P.rep a)
  exact origin_nonzero law one P cut (e.injective (v.elim _ _))

theorem origin_sections : Module.finrank k (Sections E.hom (P.rep a) ⊤) = 1 := by
  have := (law.index E).finite _ (P.line a) 1
  have van := (dimension_zero E.hom (P.rep a) 1).mpr (origin_vanishing law one P principal sep cut)
  have eq := principal_euler law one P principal sep
  rw [one,coherentEuler,Finset.sum_range_succ,Finset.sum_range_one,van] at eq
  simp only [pow_zero,Nat.cast_zero,mul_zero,add_zero] at eq
  rw [(sectionsEquiv E.hom (P.rep a)).finrank_eq]
  change dimension E.hom (P.rep a) 0 = 1
  exact_mod_cast (sq_eq_sq₀ (by positivity) (by positivity)).mp
    (show (dimension E.hom (P.rep a) 0 : ℤ)^2 = 1^2 by simpa using eq)

end
end ACSP.Arithmetic.Dihedral
