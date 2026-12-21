import ACSP.CechChainScalars

/-! # Equivariance of restriction under two involutions in characteristic two -/
namespace ACSP.Inversion.ProjectivePair.Cech.BundleChain
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {k : Type} [Field k] {X Y Z : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {r : Z ⟶ Spec (CommRingCat.of k)}
    {L : X.Modules} {M : Y.Modules} {N : Z.Modules}
    {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}
set_option maxHeartbeats 1000000

variable {a : X ⟶ X} {v : Y ⟶ Y} {d : Y ⟶ X}
    (ha : a ≫ a = 𝟙 X) (hv : v ≫ v = 𝟙 Y)
    (sq : d ≫ a = v ≫ d) (over : v ≫ q = q)
    (α : L ⟶ (pushforward a).obj L) (β : M ⟶ (pushforward v).obj M)
    (ra : chain ha α α = (pushforwardId X).inv.app L)
    (rv : chain hv β β = (pushforwardId Y).inv.app M)
    (i : (pullback d).obj L ≅ M)

include ha hv ra rv over in
theorem ratio_square (c : k)
    (eq : chain sq α (alongSection i) = chain rfl (alongSection i) β ≫
      (pushforward (v ≫ d)).map (scalarMap q M c)) :
    scalarMap q M (c^2) = 𝟙 M := by
  have u : (v ≫ d) ≫ a = d := by rw [Category.assoc,sq,← Category.assoc,hv,Category.id_comp]
  have t : v ≫ v ≫ d = d := by rw [← Category.assoc,hv,Category.id_comp]
  have e := chain_assoc ha sq (Category.comp_id d) u α α (alongSection i)
  rw [ra,chain_left_id,eq,post_chain,← chain_assoc sq rfl t u,eq,mid_chain,
    scalar_over over β,post_chain,chain_assoc rfl hv t (Category.id_comp d),
    rv,chain_right_id,Category.assoc,← CategoryTheory.Functor.map_comp] at e
  have m : scalarMap q M c ≫ scalarMap q M c = scalarMap q M (c^2) := by
    ext U x
    change scalars q U c • scalars q U c • x = scalars q U (c^2) • x
    rw [pow_two,map_mul,mul_smul]
  rw [m] at e
  have h : alongSection i ≫ (pushforward d).map (scalarMap q M (c^2)) =
      alongSection i ≫ (pushforward d).map (𝟙 M) := by
    rw [CategoryTheory.Functor.map_id,Category.comp_id]
    exact e.symm
  unfold alongSection at h
  rw [← Adjunction.homEquiv_naturality_right,← Adjunction.homEquiv_naturality_right] at h
  exact (cancel_epi i.hom).mp (((pullbackPushforwardAdjunction d).homEquiv L M).injective h)

variable [CharP k 2] [AlgebraicGeometry.IsIntegral Y] [UniversallyClosed q]
    {z : Spec (CommRingCat.of k) ⟶ Y} (rat : z ≫ q = 𝟙 _)
    (free : LocalFrameMap.locallyFreeOne M)

include ha hv ra rv over rat free in
theorem involution_square (j : (pullback v).obj M ≅ M) (hj : β = alongSection j) :
    chain sq α (alongSection i) = chain rfl (alongSection i) β := by
  subst β
  have co : chain (rfl : v ≫ d = v ≫ d) (alongSection i) (alongSection j) =
      alongSection (compositeIso rfl i j) := composite_along rfl i j
  obtain ⟨c,hc⟩ := along_constant rat free (compositeIso rfl i j) (chain sq α (alongSection i))
  rw [← co] at hc
  have e := LiftSquare.scalar_faithful rat free (ratio_square ha hv sq over α _ ra rv i c hc)
  have h : c = 1 := (sq_eq_one_iff.mp e).elim id (fun t => t.trans (CharTwo.neg_eq _))
  have m : scalarMap q M 1 = 𝟙 M := by
    ext U x
    change scalars q U 1 • x = x
    rw [map_one,one_smul]
  rw [hc,h,m,CategoryTheory.Functor.map_id,Category.comp_id]

end
end ACSP.Inversion.ProjectivePair.Cech.BundleChain

