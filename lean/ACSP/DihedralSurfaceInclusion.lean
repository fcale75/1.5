import ACSP.DihedralCurveSquare

/-! # The inclusion of the two coordinate factors with all the other coordinates zero -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000
variable {k : Type} [Field k]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
namespace CurvePower
open CurveSquare
variable {O : Type} [Ring O] {m : ℕ} (V : CurvePower k O (Fin 3 ⊕ Fin m))
local notation "p₁" => (prod.fst : V.E ⨯ V.E ⟶ V.E)
local notation "p₂" => (prod.snd : V.E ⨯ V.E ⟶ V.E)

def surface : V.E ⨯ V.E ⟶ V.X :=
  Fan.IsLimit.lift V.prod (Sum.elim ![p₁,p₂,1] (fun _ => 1))

theorem surface_proj (i : Fin 3 ⊕ Fin m) :
    V.surface ≫ V.p i = Sum.elim ![p₁,p₂,1] (fun _ => 1) i :=
  Fan.IsLimit.fac V.prod _ i

theorem surface_coord (x : pt ⟶ V.E ⨯ V.E) :
    V.coord (x ≫ V.surface) = surfacePoint m
      (Additive.ofMul (x ≫ p₁)) (Additive.ofMul (x ≫ p₂)) := by
  funext i
  rw [coord,Category.assoc,V.surface_proj]
  rcases i with i|i
  · fin_cases i <;> simp [surfacePoint,comp_one]
  simp [surfacePoint,comp_one]

theorem surface_origin : origin V.E ≫ V.surface = 1 := by
  apply V.coord_injective
  rw [V.surface_coord,CurveSquare.origin,prod.lift_fst,prod.lift_snd,ofMul_one]
  funext i
  rw [coord,one_comp,ofMul_one]
  rcases i with i|i
  · fin_cases i <;> simp [surfacePoint]
  simp [surfacePoint]

end CurvePower
end
end ACSP.Arithmetic.Dihedral
