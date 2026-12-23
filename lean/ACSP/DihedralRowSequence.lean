import ACSP.DihedralRowVanishing

/-! # Identifying the spaces of global sections in the two exact sequences -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000

variable {k D O C : Type} [Field k] [DivisionRing D] [StarRing D]
    [Ring O] [StarRing O] [AddCommGroup C] {incl : OrderEmbedding O D} {m : ℕ}
    {B : PicardAction incl (Fin 3 ⊕ Fin m) C} (R : EllipticRows B)
    (d : AbelianInvariants k) [IsAlgClosed k]


def replaceSections {U W : PullbackSpaces B k} {a : C} {H H' : Type}
    [AddCommGroup H] [Module k H] [AddCommGroup H'] [Module k H']
    (E : OriginSequence U W a H) (e : H' ≃ₗ[k] H) : OriginSequence U W a H' where
  ev := E.ev.comp e.toLinearMap
  connect := E.connect
  forget := E.forget
  before := by rw [E.before,LinearMap.range_comp_of_range_eq_top _ e.range]
  middle := E.middle
  after := E.after
  fibre := E.fibre
  natural := E.natural

namespace RowData
variable {R d} (G : RowData R d)
variable (law : AbelianLaws d) (D₀ : DivisorRestriction k (G.ordinary.space R.bundle) k)

def sectionEquiv :
    D₀.global ≃ₗ[k] Sections G.V.X.hom (G.Q.rep R.bundle) ⊤ where
  toLinearMap := 0
  invFun _ := 0
  left_inv x := D₀.no_sections.elim _ x
  right_inv x := (G.vanishing law D₀).elim _ x

def sequence (law : AbelianLaws d) :
    OriginSequence G.ordinary G.pointed R.bundle D₀.global :=
  replaceSections (G.system.origin R.bundle) (G.sectionEquiv law D₀)

end RowData
end
end ACSP.Arithmetic.Dihedral
