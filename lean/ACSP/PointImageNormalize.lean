import ACSP.PointImageRatio

/-! # Normalizing a bundle map without changing its translation identities -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X : Scheme.{0}} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {z : Spec (CommRingCat.of k) ⟶ X}
    {L : X.Modules} {U : X.Opens} {N : (Spec (CommRingCat.of k)).Modules}

set_option maxHeartbeats 800000

namespace PointImage

variable (rat : z ≫ p = 𝟙 _)
variable {P : X.Modules} {f : X ⟶ X}

theorem scalar_cancel (p : X ⟶ Spec (CommRingCat.of k)) (L : X.Modules) (a b : k)
    (e : b * a = 1) : scalarMap p L a ≫ scalarMap p L b = 𝟙 L := by
  ext U x
  change scalars p U b • scalars p U a • x = x
  rw [← mul_smul,← map_mul,e,map_one,one_smul]

def scalarIso (p : X ⟶ Spec (CommRingCat.of k)) (L : X.Modules) (c : kˣ) : L ≅ L where
  hom := scalarMap p L c.val
  inv := scalarMap p L (c⁻¹).val
  hom_inv_id := scalar_cancel p L _ _ c.inv_val
  inv_hom_id := scalar_cancel p L _ _ c.val_inv

def rescale (p : X ⟶ Spec (CommRingCat.of k)) (i : (pullback f).obj L ≅ P) (c : kˣ) :
    (pullback f).obj L ≅ P :=
  (pullback f).mapIso (scalarIso p L c) ≪≫ i

theorem rescale_eq (p : X ⟶ Spec (CommRingCat.of k)) (i : (pullback f).obj L ≅ P) (c : kˣ) :
    alongSection (rescale p i c) = scalarMap p L c.val ≫ alongSection i :=
  along_pre (scalarIso p L c) i

include rat in
theorem normalize (free : LocalFrameMap.locallyFreeOne N)
    (triv : k ≃ₗ[k] Sections p ((pushforward z).obj N) ⊤)
    (v : z ≫ f = z) (i : (pullback f).obj L ≅ P)
    (a : (pullback z).obj L ≅ N) (b : (pullback z).obj P ≅ N) :
    ∃ c : kˣ, alongSection (rescale p i c) ≫ (pushforward f).map (alongSection b) =
      alongSection a ≫ act v N := by
  obtain ⟨c,hc⟩ := ratio rat free triv (restrictIso v i b) a
  exact ⟨c,by rw [rescale_eq,Category.assoc,restrict_commutes v,← Category.assoc,hc]⟩

theorem rescale_square (i : (pullback f).obj L ≅ P) (c : kˣ)
    {t : X ⟶ X} (ht : t ≫ p = p) (α : L ⟶ (pushforward t).obj L)
    (β : (pushforward f).obj P ⟶ (pushforward t).obj ((pushforward f).obj P))
    (comm : α ≫ (pushforward t).map (alongSection i) = alongSection i ≫ β) :
    α ≫ (pushforward t).map (alongSection (rescale p i c)) =
      alongSection (rescale p i c) ≫ β := by
  have h : scalarMap p L c.val ≫ α = α ≫ (pushforward t).map (scalarMap p L c.val) :=
    scalar_equivariant p L ht α c.val
  rw [rescale_eq,Functor.map_comp,← Category.assoc,← h,Category.assoc,comm,Category.assoc]

end PointImage

end
end ACSP.Inversion.ProjectivePair.Cech

