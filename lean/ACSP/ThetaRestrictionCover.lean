import ACSP.FiberIsoDescent

namespace ACSP.Inversion.KernelCoordinates
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj ACSP.TwoLines.FiniteKernel
open ProjectivePair.Cech PicardSystem
noncomputable section
set_option maxHeartbeats 2700000
variable {k : Type} [Field k] {X Y T : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [GrpObj Y] {φ : X ⟶ Y} [IsMonHom φ] (D : KernelCoordinates φ)
    (H : (X ⨯ Y).left.Modules) (x : T ⟶ X)
local notation "g" => prod.map (𝟙 T) φ
local notation "π" => (prod.fst : T ⨯ X ⟶ T)
local notation "ρ" => (prod.snd : T ⨯ X ⟶ X)

omit [GrpObj X] [GrpObj Y] [IsMonHom φ] in
theorem parameter_cover (φ : X ⟶ Y) (T : Over (Spec (CommRingCat.of k))) :
    IsPullback (prod.snd : T ⨯ X ⟶ X) (prod.map (𝟙 T) φ) φ prod.snd := by
  refine IsPullback.mk' (prod.map_snd _ _).symm ?_ ?_
  · intro W a b ha hb
    apply prod.hom_ext _ ha
    have t := congrArg (fun m => m ≫ prod.fst) hb
    simpa only [Category.assoc,prod.map_fst,Category.comp_id] using t
  · intro W u v e
    refine ⟨prod.lift (v ≫ prod.fst) u,prod.lift_snd _ _,?_⟩
    apply prod.hom_ext
    · rw [Category.assoc,prod.map_fst,Category.comp_id,prod.lift_fst]
    rw [Category.assoc,prod.map_snd,← Category.assoc,prod.lift_snd,e]

abbrev slicePoint (φ : X ⟶ Y) (x : T ⟶ X) : T ⨯ X ⟶ X ⨯ Y :=
  prod.map x φ

omit [GrpObj X] [GrpObj Y] [IsMonHom φ] in
theorem slice_eq : g ≫ prod.map x (𝟙 Y) = slicePoint φ x := by
  rw [prod.map_map,Category.id_comp,Category.comp_id]

/-- The comparison at x, at present over the cover. The compatibility
is tested over arbitrary W and with a variable kernel point. -/
def invariantComparison : Prop :=
  let u := slicePoint φ x
  let v := slicePoint φ (1 : T ⟶ X)
  ∃ j : (Scheme.Modules.pullback u.left).obj H ≅ (Scheme.Modules.pullback v.left).obj H,
    ∀ {W : Over (Spec (CommRingCat.of k))} (p q : W ⟶ T ⨯ X) (t : W ⟶ base k D.R),
      q ≫ π = p ≫ π → q ≫ ρ = (p ≫ ρ) * (t ≫ D.inclusionMap) →
      ∀ (e : q ≫ u = p ≫ u) (d : q ≫ v = p ≫ v),
        Fiber.reindex (rfl : p.left ≫ u.left = p.left ≫ u.left)
          (rfl : p.left ≫ v.left = p.left ≫ v.left) j =
        Fiber.reindex (congrArg Over.Hom.left e) (congrArg Over.Hom.left d) j

end
end ACSP.Inversion.KernelCoordinates
