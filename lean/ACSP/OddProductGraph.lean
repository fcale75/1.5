import ACSP.OddChartBilinear
import ACSP.FirstBundleGraph
import ACSP.CechChainScalars

/-! # Transforming products by an endomorphism over the complementary factor -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
variable {k P G : Type} [Field k] [AddCommGroup P] [AddCommGroup G]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (inc₁ : P →+ G) (i : Y ⟶ X)
    {L : X.left.Modules} {N : Y.left.Modules}

set_option maxHeartbeats 1600000
variable (p : X ⟶ Y) [IsMonHom p] (split : i ≫ p = 𝟙 Y)
    (kill : ∀ x, u (.ofAdd (inc₁ x)) ≫ p = 1)

namespace SliceBundle
variable {u inc₁ i} (S : SliceBundle u inc₁ i L N)
    {o : X.left} {s : X.left ⟶ X.left} (D : Atlas X.left s o)
    {w : Y.left} {v : Y.left ⟶ Y.left} (E : Atlas Y.left v w)
    (ac : affineAcyclic L) [CharP k 2]

open ACSP.Arithmetic.HamiltonSplit Scheme.Modules BundleChain
variable {S p split kill E} {B : BasisAtZero Y.hom N E}
    {D₁ : LocalFunctions.FirstBundle k P}
    (C : S.ChartProduct p split kill E (D₁.functions.value D₁.M) B)
    [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]

variable [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    (ex : identityPoint X (IsLocalRing.closedPoint k) = o)
    (ey : identityPoint Y (IsLocalRing.closedPoint k) = w)
    (free : locallyFreeOne L) (zero : ∀ j, Subsingleton Γ(bundle L j,⊤))
    (van : ∀ j, affineAcyclic (bundle L j))

namespace ChartProduct

variable {a : X.left ⟶ X.left} (proj : a ≫ p.left = p.left)
    (α : L ⟶ (pushforward a).obj L)

include free in
omit [CharP k 2] [IsProper X.hom] [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left] in
theorem lift_of_products
    (total : ∀ y, ∃ t, chain proj (C.multiply y) α = C.multiply t)
    (vanish : ∀ x y t, chain proj (C.multiply y) α = C.multiply t →
      (t.val x = 0 ↔ y.val (-x) = 0)) :
    ∃ (c : P → kˣ) (h : D₁.functions.RegularChange (LocalFunctions.pullFrame D₁.M Neg.neg) D₁.M c),
      ∀ y, chain proj (C.multiply y) α = C.multiply (D₁.liftNegative h y) := by
  let R : Submodule k (D₁.Y × D₁.Y) :=
    { carrier := {b | chain proj (C.multiply b.1) α = C.multiply b.2}
      zero_mem' := by
        have h := C.multiply_add free 0 0
        rw [zero_add] at h
        have z : C.multiply 0 = 0 := (add_left_cancel (h.symm.trans (add_zero _).symm))
        change chain proj (C.multiply 0) α = C.multiply 0
        rw [z,chain,Limits.zero_comp]
      add_mem' := by
        rintro ⟨u,v⟩ ⟨w,z⟩ (h : chain proj (C.multiply u) α = C.multiply v)
          (g : chain proj (C.multiply w) α = C.multiply z)
        change chain proj (C.multiply (u+w)) α = C.multiply (v+z)
        rw [C.multiply_add free,C.multiply_add free,← h,← g]
        unfold chain
        rw [Preadditive.add_comp]
      smul_mem' := by
        rintro r ⟨u,v⟩ (h : chain proj (C.multiply u) α = C.multiply v)
        change chain proj (C.multiply (r • u)) α = C.multiply (r • v)
        rw [C.multiply_smul free,C.multiply_smul free,pre_chain,h] }
  exact D₁.change_of_graph R total vanish

end ChartProduct
end SliceBundle
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
