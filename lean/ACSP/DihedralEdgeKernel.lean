import ACSP.DihedralFirstFunctor

/-! # A class which vanishes upstairs already vanishes in the direct image

Replace the last term of the pushed sequence by the cokernel of its
first arrow. Exactness in the middle makes this cokernel a subsheaf
of the last term. The two sequences therefore detect exactly the
same lifts of a section.
-/
namespace ACSP.Inversion.ProjectivePair.Cech.FirstPull
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
noncomputable section
set_option maxHeartbeats 1800000
variable {X Y Z : TopCat.{0}}
    {F : TopCat.Sheaf AddCommGrpCat.{0} X} {G : TopCat.Sheaf AddCommGrpCat.{0} Y}
    {H : TopCat.Sheaf AddCommGrpCat.{0} Z}
    (f : Y ⟶ X) (g : Z ⟶ Y)

variable {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)}
    {T : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} Y)}
    {U : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} Z)}

attribute [local instance] extFirst
variable {f g}


variable {R : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)}

abbrev truncate (R : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)) :=
  ShortComplex.mk _ _ (cokernel.condition R.f)

theorem truncate_short [Mono R.f] : (truncate R).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel R.f)
  mono_f := inferInstanceAs (Mono R.f)
  epi_g := inferInstanceAs (Epi (cokernel.π R.f))

def factor (e : S.ShortExact) (v : S ⟶ R) : S ⟶ truncate R := by
  have h : S.f ≫ v.τ₂ ≫ cokernel.π R.f = 0 := by
    rw [← Category.assoc,← v.comm₁₂,Category.assoc,cokernel.condition,comp_zero]
  exact ⟨v.τ₁,v.τ₂,e.gIsCokernel.desc (CokernelCofork.ofπ _ h),v.comm₁₂,
    (e.gIsCokernel.fac (CokernelCofork.ofπ _ h) WalkingParallelPair.one).symm⟩

theorem factor_comp (e : S.ShortExact) (v : S ⟶ R) :
    (factor e v).τ₃ ≫ cokernel.desc R.f R.g R.zero = v.τ₃ := by
  have := e.epi_g
  apply (cancel_epi S.g).mp
  rw [← Category.assoc,← (factor e v).comm₂₃]
  change (v.τ₂ ≫ cokernel.π R.f) ≫ _ = _
  rw [Category.assoc,cokernel.π_desc,v.comm₂₃]

theorem factor_lift (e : S.ShortExact) (d : R.Exact) (v : S ⟶ R)
    (x : sections S.X₃) (y : sections R.X₂)
    (h : R.g.hom.app (.op ⊤) y = v.τ₃.hom.app (.op ⊤) x) :
    (cokernel.π R.f).hom.app (.op ⊤) y = (factor e v).τ₃.hom.app (.op ⊤) x := by
  obtain ⟨a,rfl⟩ := ((wholeObject X).eval S.X₃).surjective x
  obtain ⟨b,rfl⟩ := ((wholeObject X).eval R.X₂).surjective y
  rw [← (wholeObject X).natural,← (wholeObject X).natural] at h ⊢
  have := d.mono_cokernelDesc
  apply congrArg ((wholeObject X).eval _)
  apply (cancel_mono (cokernel.desc R.f R.g R.zero)).mp
  rw [Category.assoc,cokernel.π_desc,Category.assoc,factor_comp]
  exact ((wholeObject X).eval _).injective h

end
end ACSP.Inversion.ProjectivePair.Cech.FirstPull
