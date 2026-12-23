import ACSP.GeometricIndexConstruction

/-! # The elliptic endomorphism rank bound applies to the ring on points -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap Index
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve PicardSystem
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

/-- Rank at most four for any additive subgroup of geometric
endomorphisms of an elliptic curve. -/
def ellipticEndRank {k : Type} [Field k] (D : AbelianInvariants k) : Prop :=
  ∀ (E : Over (Spec (CommRingCat.of k))) [GrpObj E] [IsCommMonObj E]
    [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left], D.dim E = 1 →
    ∀ (A : Type) [AddCommGroup A] (f : A → (E ⟶ E)), Function.Injective f →
    (∀ a, IsMonHom (f a)) → (∀ a b, f (a+b) = f a * f b) → Module.rank ℤ A ≤ 4

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] {D : AbelianInvariants k}
    {E : Over (Spec (CommRingCat.of k))} [GrpObj E] [IsProper E.hom]
    [AlgebraicGeometry.IsIntegral E.left]
    (u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))

theorem ellipticEndRank.on_curve (rank : ellipticEndRank D) (one : D.dim E = 1) :
    Module.rank ℤ (curveEnd u) ≤ 4 := by
  have := SquareZero.comm_of_points u
  have ex (a : curveEnd u) : ∃ f : E ⟶ E, ∀ x : Points k,
      u (.ofAdd x) ≫ f = u (.ofAdd (a.val x)) := a.property
  choose f hf using ex
  refine rank E one (curveEnd u) f ?_ (fun a => SquareZero.hom_of_labels u u (f a) a.val
    (hf a)) ?_
  · intro a b h
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    apply Multiplicative.ofAdd.injective
    apply u.injective
    exact (hf a x).symm.trans ((congrArg (fun j => u (.ofAdd x) ≫ j) h).trans (hf b x))
  · intro a b
    apply proper_ext
    intro z
    obtain ⟨x,rfl⟩ := u.surjective z
    change u (.ofAdd x.toAdd) ≫ _ = u (.ofAdd x.toAdd) ≫ _
    rw [comp_mul,hf,hf,hf,← map_mul]
    rfl

end
end ACSP.Inversion.ProjectivePair.Cech
