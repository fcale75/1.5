import ACSP.DihedralAllMatrices

/-! # Matrices of polarizations relative to the product of the origin classes -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000
variable {k : Type} [Field k]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap
open scoped Matrix.Module
namespace CurvePower
variable {O I : Type} [Ring O] [Fintype I] [DecidableEq I]
    [IsAlgClosed k] (V : CurvePower k O I)
attribute [local instance] commutative
variable {A C : Type} [AddCommGroup A] [AddCommGroup C]
    (P : PicardSystem V.E.left A) (Q : PicardSystem V.X.left C) (a : A)

structure Polarization where
  mat : C → Matrix I I O
  spec : ∀ (b : C) (z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ V.X),
    changeAt Q z b = changeAt Q (z ≫ V.matrix (mat b)) (principalClass V.p P Q a)

attribute [local instance] PrincipalRR.hom

def polarization {d : AbelianInvariants k} (law : AbelianLaws d)
    (pr : d.principal (X := V.E) (P.rep a))
    (full : ∀ f : V.E ⟶ V.E, IsMonHom f → ∃ b, V.endo b = f) :
    V.Polarization P Q a := by
  let H := principalClass V.p P Q a
  have hp := (law.products V.p V.prod).principal P Q a pr
  let D := ((law.index V.X).rr Q H hp).some
  let ex := fun b => V.matrix_exists full (D.polar b)
  refine ⟨fun b => (ex b).choose,?_⟩
  intro b z
  rw [(ex b).choose_spec]
  exact D.translation b z

namespace Polarization
variable {V P Q a} (F : V.Polarization P Q a)

theorem entry (b : C) (z : pt ⟶ V.X) (i : I) :
    axisTest V.p V.prod P Q i z b = changeAt P (z ≫ V.matrix (F.mat b) ≫ V.p i) a := by
  rw [axisTest,AddMonoidHom.comp_apply,F.spec,← Category.assoc]
  exact test_principal V.p V.prod P Q i _ a

end Polarization
end CurvePower
end
end ACSP.Arithmetic.Dihedral
