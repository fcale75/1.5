import ACSP.EtaleRetract
import ACSP.KernelFactorIsogeny

/-! # A finite étale cover on the kernel from a compatible retraction -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology.Projection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k]
    {X Y T P : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    [IsProper X.hom] [IsProper T.hom]
    (p : X ⟶ Y) [IsMonHom p] (i : Y ⟶ X) [IsMonHom i] (split : i ≫ p = 𝟙 Y)
    (q : P ⟶ X) [Etale q.left] (a : T ⟶ P) (b : P ⟶ T)
local notation "K₀" => equalizer p (1 : X ⟶ Y)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

theorem cover_retract (left : a ≫ b = 𝟙 T) (ha : (a ≫ q) ≫ p = 1)
    (onto : ∀ x : pt ⟶ K₀, ∃ t : pt ⟶ T, t ≫ a ≫ q = x ≫ inclusion p)
    (back : b ≫ a ≫ q = q ≫ first p i split ≫ inclusion p) :
    let f := (a ≫ q) ≫ first p i split
    IsFinite f.left ∧ Etale f.left ∧ Surjective f.left := by
  intro f
  have := kernel_proper p i split
  have fac : f ≫ inclusion p = a ≫ q := factor_inclusion p i split _ ha
  have sq : b ≫ f = q ≫ first p i split := by
    apply (cancel_mono (inclusion p)).mp
    rw [Category.assoc,fac,back,Category.assoc]
  have et : Etale f.left :=
    etale_retract f.left q.left a.left b.left (inclusion p).left (first p i split).left
      (congrArg (fun z : T ⟶ T => z.left) left)
      (congrArg (fun z : K₀ ⟶ K₀ => z.left) (inclusion_first p i split))
      (congrArg (fun z : T ⟶ X => z.left) fac.symm)
      (congrArg (fun z : P ⟶ K₀ => z.left) sq)
  have := etale_quasi_finite f.left
  have := over_proper f
  refine ⟨IsFinite.of_isProper_of_locallyQuasiFinite _,et,proper_surjective f ?_⟩
  intro x
  obtain ⟨t,ht⟩ := onto x
  refine ⟨t,(cancel_mono (inclusion p)).mp ?_⟩
  rw [Category.assoc,fac,ht]

end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology.Projection
