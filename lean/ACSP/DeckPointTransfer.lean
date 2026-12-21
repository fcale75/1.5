import ACSP.DeckTensorCharacter
import ACSP.DeckMultiplication
import ACSP.RestrictTranslations

/-! # Character values under a homomorphism and a change of level -/
namespace ACSP.Inversion.ProjectivePair.Cech.DeckValue
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap OddCohomology
noncomputable section
variable {k : Type} [Field k] {G H : Type} [AddCommGroup G] [AddCommGroup H]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    [IsCommMonObj X] [IsCommMonObj Y]
    {u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)}
    {v : Multiplicative H ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y)}
    {L : X.left.Modules} {M : Y.left.Modules}
    {x : G} {y : H} {a b : kˣ} {j : OddIndex}
set_option maxHeartbeats 1400000

def atPoint (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (j : OddIndex) (L : X.left.Modules) (x : G) (a : kˣ) : Prop :=
  ∃ e : translate u x ≫ times X j = times X j, onLine X.hom (times X j) L e a

omit [IsCommMonObj X] in
theorem atPoint.unique [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    (h : atPoint u j L x a) (g : atPoint u j L x b) : a = b :=
  h.choose_spec.unique (OddCohomology.identity_rat (X := X)) (Over.w ((𝟙 X)^j.n)) g.choose_spec

omit [IsCommMonObj X] in
theorem atPoint.map (r : Y ⟶ X) [IsMonHom r]
    (i : (Scheme.Modules.pullback r.left).obj L ≅ M)
    (pt : v (.ofAdd y) ≫ r = u (.ofAdd x)) (kill : j.n • y = 0)
    (h : atPoint u j L x a) : atPoint v j M y a := by
  have sq : r.left ≫ times X j = times Y j ≫ r.left := by
    change (r ≫ (𝟙 X)^j.n).left = (((𝟙 Y)^j.n) ≫ r).left
    rw [comp_pow,pow_comp,Category.comp_id,Category.id_comp]
  have tr : r.left ≫ translate u x = translate v y ≫ r.left := by
    have t := translate_natural r (v (.ofAdd y))
    rw [pt] at t
    exact congrArg Over.Hom.left t.symm
  have d := fixed v kill
  exact ⟨d,h.choose_spec.pull sq i (Over.w ((𝟙 X)^j.n)) (Over.w ((𝟙 Y)^j.n)) (Over.w r) d tr⟩

theorem atPoint.raise {z : G} (m : OddIndex) (eq : m.n • z = x)
    (kill : (m*j).n • z = 0) (h : atPoint u j L x a) : atPoint u (m*j) L z a := by
  have sq : times X m ≫ times X j = times X (m*j) ≫ 𝟙 X.left := by
    rw [times_mul,Category.comp_id]
  have tr := move_times u z m
  rw [eq] at tr
  have d := fixed u kill
  exact ⟨d,h.choose_spec.pull sq ((Scheme.Modules.pullbackId X.left).app L)
    (Over.w ((𝟙 X)^j.n)) (Over.w ((𝟙 X)^(m*j).n)) (Over.w ((𝟙 X)^m.n)) d tr.symm⟩
end
end ACSP.Inversion.ProjectivePair.Cech.DeckValue
