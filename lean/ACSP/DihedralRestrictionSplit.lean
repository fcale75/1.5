import ACSP.DihedralRestrictionLifting
import ACSP.DihedralFirstDivisor

/-! # A restriction onto a retract of the divisor -/
namespace ACSP.Inversion.ProjectivePair.Cech.FirstPull
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Scheme.Modules
noncomputable section
set_option maxHeartbeats 2000000
open BundleChain
variable {k : Type} [Field k] {X Y : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {f : Y ⟶ X} {g : X ⟶ Y} {S : ShortComplex X.Modules} {M : Y.Modules}

theorem through_identity (a : M ⟶ (pushforward (𝟙 Y)).obj M) [IsIso a]
    (q : Y ⟶ Spec (CommRingCat.of k)) :
    Function.Surjective (induced (Category.id_comp q) a) := by
  let b : M ⟶ M := a ≫ (pushforwardId Y).hom.app M
  intro x
  refine ⟨coefficient q (inv b) x,?_⟩
  have e : b ≫ (pushforwardId Y).inv.app M = a := by
    rw [show b = a ≫ _ from rfl,Category.assoc,Iso.hom_inv_id_app,Category.comp_id]
  have h := coefficient_comp q (inv b) b x
  rw [IsIso.inv_hom_id,coefficient_id] at h
  refine Eq.trans ?_ h.symm
  unfold coefficient
  rw [e]

theorem restrict_onto (hf : f ≫ p = q) (hg : g ≫ q = p) (ret : f ≫ g = 𝟙 Y)
    (a : S.X₂ ⟶ (pushforward f).obj M)
    (b : S.X₃ ⟶ (pushforward f).obj M) (c : M ⟶ (pushforward g).obj S.X₃)
    (fac : S.g ≫ b = a) (split : IsIso (chain ret c b))
    (sur : Function.Surjective (coefficient p S.g)) :
    Function.Surjective (induced hf a) := by
  intro y
  obtain ⟨z,hz⟩ := through_identity (chain ret c b) q y
  obtain ⟨w,hw⟩ := sur (induced hg c z)
  refine ⟨w,?_⟩
  have eq : S.g ≫ b = a ≫ (pushforward f).map (𝟙 M) := by rw [CategoryTheory.Functor.map_id,Category.comp_id,fac]
  have t := coefficient_natural hf S.g (𝟙 M) a b eq w
  rw [coefficient_id,hw,← induced_comp hg hf (Category.id_comp q) ret,hz] at t
  exact t

end
end ACSP.Inversion.ProjectivePair.Cech.FirstPull
