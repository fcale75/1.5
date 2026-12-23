import ACSP.DihedralPlaneCoordinates

/-! # Multiplying by a generator of global sections is projectively natural -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap BundleChain FirstPull
noncomputable section
set_option maxHeartbeats 1900000
variable {k : Type} [Field k] {X Y : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {x : Spec (CommRingCat.of k) ⟶ X} {y : Spec (CommRingCat.of k) ⟶ Y}
    {d : Y ⟶ X} {f : X ⟶ X} {g : Y ⟶ Y}
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (P : PicardSystem X A) (Q : PicardSystem Y B)
    (rx : x ≫ p = 𝟙 _) (ry : y ≫ q = 𝟙 _)
    {a : A} {b : B} (h : y ≫ d = x)
    (i : (pullback d).obj (P.rep a) ≅ Q.rep b)
namespace PointRestriction
variable (sec : functions Y ⟶ Q.vanishing ry b)
    (v : y ≫ g = y) (t : Q.pullClass Q g b = b)

def spans : Prop :=
  ∀ w : Sections q (Q.rep b) ⊤, ∃ c : k,
    w = c • (show Sections q (Q.rep b) ⊤ from
      (sec ≫ Q.includeVanishing ry b).app ⊤ (constantOne ⊤))

theorem ordinary_scalar (gen : spans Q ry sec) :
    ∃ c : k, (sec ≫ Q.includeVanishing ry b) ≫ Q.arrow ry v t =
      functionsMap g ≫ (pushforward g).map (sec ≫ Q.includeVanishing ry b) ≫
        (pushforward g).map (scalarMap q (Q.rep b) c) := by
  let l := sec ≫ Q.includeVanishing ry b
  obtain ⟨c,hc⟩ := gen ((l ≫ Q.arrow ry v t).app ⊤ (constantOne ⊤))
  refine ⟨c,unit_ext ?_⟩
  change (l ≫ Q.arrow ry v t).app ⊤ (constantOne ⊤) =
    (scalarMap q (Q.rep b) c).app ⊤ (l.app ⊤ ((functionsMap g).app ⊤ (constantOne ⊤)))
  erw [map_one_section]
  exact hc

theorem section_scalar (gen : spans Q ry sec) :
    ∃ c : k, sec ≫ Q.idealArrow ry v t =
      functionsMap g ≫ (pushforward g).map (sec ≫ scalarMap q (Q.vanishing ry b) c) := by
  obtain ⟨c,hc⟩ := ordinary_scalar Q ry sec v t gen
  refine ⟨c,?_⟩
  apply (cancel_mono ((pushforward g).map (Q.includeVanishing ry b))).mp
  rw [Category.assoc,Q.ideal_square,← Category.assoc,hc,Category.assoc,
      ← Functor.map_comp,Category.assoc,← scalar_natural,← Category.assoc,
      Functor.map_comp]

theorem scaled_coefficient {L M : Y.Modules} (l : L ⟶ M) (c : k) (w : space q L) :
    coefficient q (l ≫ scalarMap q M c) w = c • coefficient q l w := by
  unfold coefficient
  have h : scalarMap q M c ≫ (pushforwardId Y).inv.app M =
      (pushforwardId Y).inv.app M ≫ (pushforward (𝟙 Y)).map (scalarMap q M c) :=
    (pushforwardId Y).inv.naturality _
  rw [Category.assoc,h,← Category.assoc,induced_scalar]

theorem multiply (gen : spans Q ry sec) (hg : g ≫ q = q) :
    ∃ c : k, ∀ w, induced hg (Q.idealArrow ry v t) (coefficient q sec w) =
      c • coefficient q sec (induced hg (functionsMap g) w) := by
  obtain ⟨c,hc⟩ := section_scalar Q ry sec v t gen
  refine ⟨c,fun w => ?_⟩
  rw [← coefficient_natural hg _ _ _ _ hc,scaled_coefficient]

end PointRestriction
end
end ACSP.Inversion.ProjectivePair.Cech
