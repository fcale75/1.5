import ACSP.PairingCompositionTest
import ACSP.FiberPullAssociativity

namespace ACSP.Inversion.ProjectivePair.Cech.TensorPairing
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
noncomputable section
set_option maxHeartbeats 2800000
variable {X Y Z A B C : Scheme.{0}} {M : A.Modules} {N : B.Modules} {L : C.Modules}
    {a : X ⟶ A} {b : X ⟶ B} {c : X ⟶ C}
    {i : Y ⟶ A} {j : Y ⟶ B} {k : Y ⟶ C}
    {u : Z ⟶ A} {v : Z ⟶ B} {w : Z ⟶ C}
    {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}
    (T : TensorPairing ((pullback a).obj M) ((pullback b).obj N) ((pullback c).obj L))
    (l : locallyFreeOne M) (m : locallyFreeOne N)

/-- Evaluate a tensor product in three specified fibers. -/
def fiber (fa : f ≫ a = i) (fb : f ≫ b = j) (fc : f ≫ c = k) :
    TensorPairing ((pullback i).obj M) ((pullback j).obj N) ((pullback k).obj L) :=
  T.alongIso (pullback_line_class a l) (pullback_line_class b m)
    (compositePull M fa) (compositePull N fb) (compositePull L fc)

theorem fiber_across (fa : f ≫ a = i) (fb : f ≫ b = j) (fc : f ≫ c = k) :
    T.Across (T.fiber l m fa fb fc) (compositePull M fa) (compositePull N fb)
      (compositePull L fc) :=
  T.alongIso_across (pullback_line_class a l) (pullback_line_class b m) _ _ _

theorem fiber_change (fa : f ≫ a = i) (fb : f ≫ b = j) (fc : f ≫ c = k)
    (ha : h ≫ a = u) (hb : h ≫ b = v) (hc : h ≫ c = w)
    (gf : g ≫ f = h) (gi : g ≫ i = u) (gj : g ≫ j = v) (gk : g ≫ k = w) :
    (T.fiber l m fa fb fc).Across (T.fiber l m ha hb hc)
      (compositePull M gi) (compositePull N gj) (compositePull L gk) := by
  apply (T.fiber_across l m fa fb fc).of_comp (pullback_line_class a l)
    (pullback_line_class b m) _ _ _ gf
  rw [Fiber.pull_assoc M fa gf gi ha,Fiber.pull_assoc N fb gf gj hb,
      Fiber.pull_assoc L fc gf gk hc]
  exact T.fiber_across l m ha hb hc

variable {i' : Y ⟶ A} {j' : Y ⟶ B} {k' : Y ⟶ C}
    {u' : Z ⟶ A} {v' : Z ⟶ B} {w' : Z ⟶ C}
    {f' : Y ⟶ X} {h' : Z ⟶ X}

theorem fiber_respects (fa : f ≫ a = i) (fb : f ≫ b = j) (fc : f ≫ c = k)
    (fa' : f' ≫ a = i') (fb' : f' ≫ b = j') (fc' : f' ≫ c = k')
    (ha : h ≫ a = u) (hb : h ≫ b = v) (hc : h ≫ c = w)
    (ha' : h' ≫ a = u') (hb' : h' ≫ b = v') (hc' : h' ≫ c = w')
    (gf : g ≫ f = h) (gi : g ≫ i = u) (gj : g ≫ j = v) (gk : g ≫ k = w)
    (gf' : g ≫ f' = h') (gi' : g ≫ i' = u') (gj' : g ≫ j' = v') (gk' : g ≫ k' = w')
    {d : (pullback i).obj M ≅ (pullback i').obj M}
    {e : (pullback j).obj N ≅ (pullback j').obj N}
    {r : (pullback k).obj L ≅ (pullback k').obj L}
    (eq : (T.fiber l m fa fb fc).Respects (T.fiber l m fa' fb' fc') d e r) :
    (T.fiber l m ha hb hc).Respects (T.fiber l m ha' hb' hc')
      (Fiber.reindex gi gi' d) (Fiber.reindex gj gj' e) (Fiber.reindex gk gk' r) :=
  (T.fiber_change l m fa fb fc ha hb hc gf gi gj gk).respects_after
    (pullback_line_class i l) (pullback_line_class j m)
    (T.fiber_change l m fa' fb' fc' ha' hb' hc' gf' gi' gj' gk') eq

end
end ACSP.Inversion.ProjectivePair.Cech.TensorPairing
