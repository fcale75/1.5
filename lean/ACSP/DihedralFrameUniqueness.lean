import ACSP.DihedralPointFrame

/-! # Uniqueness and composition of normalized bundle maps -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
noncomputable section
set_option maxHeartbeats 1500000
variable {k C : Type} [Field k] [AddCommGroup C] {X : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)} {z : Spec (CommRingCat.of k) ⟶ X}
    (Q : PicardSystem X C) (rat : z ≫ p = 𝟙 _)
    {a b c : C} {f g h : X ⟶ X}
open BundleChain

theorem normalized_iff (u : z ≫ f = z) (l : Q.rep a ⟶ (pushforward f).obj (Q.rep b)) :
    Q.Normalized rat u l ↔ chain u l (Q.evaluate rat b) = Q.evaluate rat a := by
  unfold Normalized PointImage.act
  rw [← cancel_mono ((combineImages f u).hom.app (Q.fiberZero z)),Category.assoc,
    Category.assoc,Iso.inv_hom_id_app,Category.comp_id]
  rfl

theorem normalized_one (a : C) :
    Q.Normalized rat (Category.comp_id z) ((pushforwardId X).inv.app (Q.rep a)) :=
  (Q.normalized_iff rat _ _).mpr (chain_left_id _)

theorem normalized_comp {l : Q.rep a ⟶ (pushforward f).obj (Q.rep b)}
    {m : Q.rep b ⟶ (pushforward g).obj (Q.rep c)}
    {u : z ≫ f = z} {v : z ≫ g = z} (w : z ≫ h = z) (e : g ≫ f = h)
    (hl : Q.Normalized rat u l) (hm : Q.Normalized rat v m) :
    Q.Normalized rat w (chain e l m) := by
  rw [Q.normalized_iff rat] at hl hm ⊢
  rw [chain_assoc e v w u,hm,hl]

theorem normalized_unique [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p]
    (hf : f ≫ p = p) {u : z ≫ f = z}
    (i : (pullback f).obj (Q.rep a) ≅ Q.rep b)
    {l : Q.rep a ⟶ (pushforward f).obj (Q.rep b)}
    (hi : Q.Normalized rat u (alongSection i)) (hl : Q.Normalized rat u l) :
    l = alongSection i := by
  obtain ⟨s,hs⟩ := along_constant rat (Q.line b) i l
  rw [← scalar_over hf] at hs
  rw [Q.normalized_iff rat] at hi hl
  rw [hs,pre_chain,hi,scalar_natural] at hl
  have eq := (cancel_epi (Q.evaluate rat a)).mp (hl.trans (Category.comp_id _).symm)
  have es := congrArg (fun d => onSections p d ⊤ (Q.atPoint rat 1)) eq
  rw [scalarMap_apply,← _root_.map_smul,smul_eq_mul,mul_one] at es
  have one : s = 1 := (Q.atPoint rat).injective es
  have e1 : scalarMap p (Q.rep a) 1 = 𝟙 _ := by
    ext U x
    change scalars p U 1 • x = x
    rw [map_one,one_smul]
  rw [hs,one,e1,Category.id_comp]

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
