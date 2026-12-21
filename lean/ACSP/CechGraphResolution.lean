import ACSP.ThetaFirstEdge

/-! # A common resolution for a map of sheaves

Embed the source in the sum of the two middle terms, using the
given map in the second coordinate. Both projections now give maps
of short complexes. Only the first complex must start with a mono.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts
variable {X : Scheme.{0}} {R T : ShortComplex X.Modules} (a : R.X₁ ⟶ T.X₁)

set_option maxHeartbeats 800000

theorem flasque_sum (M N : X.Modules) [TopCat.Presheaf.IsFlasque M.presheaf]
    [TopCat.Presheaf.IsFlasque N.presheaf] :
    TopCat.Presheaf.IsFlasque (M ⊞ N).presheaf := by
  constructor
  intro U V i
  apply (AddCommGrpCat.epi_iff_surjective _).mpr
  intro x
  obtain ⟨y,hy⟩ := (AddCommGrpCat.epi_iff_surjective (M.presheaf.map i)).mp inferInstance
    ((biprod.fst : M ⊞ N ⟶ M).app V.unop x)
  obtain ⟨z,hz⟩ := (AddCommGrpCat.epi_iff_surjective (N.presheaf.map i)).mp inferInstance
    ((biprod.snd : M ⊞ N ⟶ N).app V.unop x)
  let l : M ⟶ M ⊞ N := biprod.inl
  let r : N ⟶ M ⊞ N := biprod.inr
  refine ⟨l.app U.unop y + r.app U.unop z,?_⟩
  have left : (M ⊞ N).presheaf.map i (l.app U.unop y) =
      l.app V.unop (M.presheaf.map i y) :=
    congrArg (fun g : Γ(M,U.unop) ⟶ Γ(M ⊞ N,V.unop) => g y)
      (l.mapPresheaf.naturality i).symm
  have right : (M ⊞ N).presheaf.map i (r.app U.unop z) =
      r.app V.unop (N.presheaf.map i z) :=
    congrArg (fun g : Γ(N,U.unop) ⟶ Γ(M ⊞ N,V.unop) => g z)
      (r.mapPresheaf.naturality i).symm
  rw [map_add,left,right,hy,hz]
  change (biprod.fst ≫ l + biprod.snd ≫ r).app V.unop x = x
  rw [show biprod.fst ≫ l + biprod.snd ≫ r = 𝟙 (M ⊞ N) from biprod.total]
  rfl

def graphIn : R.X₁ ⟶ R.X₂ ⊞ T.X₂ := biprod.lift R.f (a ≫ T.f)

abbrev graphResolution := ShortComplex.mk _ _ (cokernel.condition (graphIn a))

theorem graph_exact [Mono R.f] : (graphResolution a).ShortExact := by
  have : Mono (graphIn a) := mono_of_mono_fac (show graphIn a ≫ biprod.fst = R.f from
    biprod.lift_fst _ _)
  exact { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (graphIn a)) }

def graphLeft : graphResolution a ⟶ R := by
  have z : graphIn a ≫ biprod.fst ≫ R.g = 0 := by
    rw [← Category.assoc,graphIn,biprod.lift_fst,R.zero]
  exact ⟨𝟙 _,biprod.fst,cokernel.desc _ _ z,by
    change 𝟙 _ ≫ R.f = graphIn a ≫ biprod.fst
    rw [Category.id_comp,graphIn,biprod.lift_fst],(cokernel.π_desc _ _ z).symm⟩

def graphRight : graphResolution a ⟶ T := by
  have z : graphIn a ≫ biprod.snd ≫ T.g = 0 := by
    rw [← Category.assoc,graphIn,biprod.lift_snd,Category.assoc,T.zero,comp_zero]
  exact ⟨a,biprod.snd,cokernel.desc _ _ z,(biprod.lift_snd _ _).symm,
    (cokernel.π_desc _ _ z).symm⟩

end
end ACSP.Inversion.ProjectivePair.Cech

