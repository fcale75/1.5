import ACSP.DihedralPoincareTest
import ACSP.DihedralFrameGram

/-! # The product bundle and its polarization by translation on the scheme -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
variable {k : Type} [Field k] {E X : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj X]
    {m : ℕ} (p : (Fin 3 ⊕ Fin m) → (X ⟶ E)) [∀ i, IsMonHom (p i)]
    (prod : IsLimit (Fan.mk (f := fun _ : (Fin 3 ⊕ Fin m) => E) X p))
    {A C : Type} [AddCommGroup A] [AddCommGroup C]
    (R : PicardSystem E.left A) (Q : PicardSystem X.left C)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
open Hermitian.Form.UnitPair
local notation "J" => Fin 3 ⊕ Fin m
local notation "x₀" => (Sum.inl (0 : Fin 3) : Fin 3 ⊕ Fin m)
local notation "y₀" => (Sum.inl (1 : Fin 3) : Fin 3 ⊕ Fin m)
local notation "z₀" => (Sum.inl (2 : Fin 3) : Fin 3 ⊕ Fin m)

def geometricLine (a : A) (t : pt ⟶ E) : C :=
  crossClass p R Q a x₀ z₀ + R.pullClass Q (p y₀).left a +
    ∑ j : Fin m, R.pullClass Q (p (.inr j)).left (R.pullClass R (rightTranslate t).left a)

variable [IsAlgClosed k] [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    [GeometricallyIntegral E.hom] [IsCommMonObj E] (S : PicardProducts E)

include S in
theorem test_line (i : J) (z : pt ⟶ X) (a : A) (t : pt ⟶ E) :
    axisTest p prod R Q i z (geometricLine p R Q a t) =
      changeAt R (z ≫ p (swap m i)) a := by
  rw [geometricLine,map_add,map_add,test_cross p prod R Q S _ _ _ (by simp : x₀ ≠ z₀),
    test_coordinate,map_sum]
  simp only [test_coordinate,change_translate R S]
  rcases i with i | i
  · fin_cases i <;> simp [swap,Equiv.swap_apply_def]
  simp [swap,Equiv.swap_apply_def]

end
end ACSP.Arithmetic.Dihedral
