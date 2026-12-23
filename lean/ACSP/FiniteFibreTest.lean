import ACSP.SingleFibreFinite

/-! # Testing a fibre on its own coordinate algebra -/
namespace ACSP.OriginDivisor
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion.ProjectivePair Inversion.ProjectivePair.Cech LocalFrameMap
open TwoLines.FiniteKernel
noncomputable section
open scoped Classical
set_option maxHeartbeats 2800000
variable {k B : Type} [Field k] [CommRing B] [Algebra k B]

variable [IsAlgClosed k] {X Y : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] [IsSeparated Y.hom]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

theorem test_fibre (f : X ⟶ Y) (b : pt ⟶ X)
    (h : ∀ x : pt ⟶ X, x ≫ f = b ≫ f → x = b)
    (test : ∀ (R : Type) [CommRing R] [Algebra k R] [FiniteDimensional k R]
        [Subsingleton (base k R).left], (R →ₐ[k] k) → ∀ x : base k R ⟶ X,
        x ≫ f = toBase _ ≫ b ≫ f → x = toBase _ ≫ b)
    {T : Over (Spec (CommRingCat.of k))} (x : T ⟶ X)
    (hx : x ≫ f = toBase T ≫ b ≫ f) : x = toBase T ≫ b := by
  let K := pullback f (b ≫ f)
  obtain ⟨sub,fin⟩ := finite_fibre f b h
  obtain ⟨R,cr,alg,fd,⟨e⟩⟩ := coordinates (H := K)
  have : Subsingleton (base k R).left := by
    have iso : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
    exact ⟨fun u v => e.hom.left.injective (sub.elim _ _)⟩
  let origin : pt ⟶ K := pullback.lift b (𝟙 _) (Category.id_comp _).symm
  let a := (points e k).symm (toBase _ ≫ origin)
  have q : pullback.snd f (b ≫ f) = toBase K := by
    ext1
    exact (Category.comp_id _).symm.trans (Over.w _)
  have eq : pullback.fst f (b ≫ f) = toBase K ≫ b := by
    apply (cancel_epi e.hom).mp
    rw [← Category.assoc,comp_toBase]
    apply test R a
    rw [Category.assoc,pullback.condition,q,← Category.assoc,comp_toBase]
  let g := pullback.lift x (toBase T) hx
  calc
    x = g ≫ pullback.fst f (b ≫ f) := (pullback.lift_fst _ _ _).symm
    _ = _ := by rw [eq,← Category.assoc,comp_toBase]

end
end ACSP.OriginDivisor
