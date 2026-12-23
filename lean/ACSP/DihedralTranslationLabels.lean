import ACSP.DihedralTorsionLabels
import ACSP.DihedralThetaOperators

/-! # Label the theta group by the actual elliptic torsion -/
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
    (U : PullbackSpaces B k) (d : AbelianInvariants k)
namespace ProductModel
variable {R U d} (G : ProductModel R U d)
local notation "J" => Fin 3 ⊕ Fin m
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
variable {Y : Type} [AddCommGroup Y] {n : ℕ}
variable {T : Type} [Group T] [IsAlgClosed k] (law : AbelianLaws d)

/-- The projection of the theta group to all geometric points,
before identifying the image. -/
structure Translations (G : ProductModel R U d) (b : C) (T : Type) [Group T] where
  ext : ThetaExtension k T (pt ⟶ G.X)
  image : ∀ z, G.Q.pullClass G.Q (rightTranslate z).left b = b ↔ ∃ t, ext.q t = z
  op : T →* U.space b ≃ₗ[k] U.space b
  scalar : ∀ a w, op (ext.scalar a) w = a.val • w

namespace Torsion
variable {G} (e : G.Torsion n Y) (H : G.Translations (n • R.bundle) T)

include law in
theorem lift_label (x : T) : ∃ v, e.labels v = H.ext.q x :=
  (e.image_labels law _).mp ((H.image _).mpr ⟨x,rfl⟩)

def labelMap (law : AbelianLaws d) : T →* Multiplicative ((J) → Y) where
  toFun x := (e.lift_label law H x).choose
  map_one' := e.inj (by rw [(e.lift_label law H 1).choose_spec,map_one,map_one])
  map_mul' x y := e.inj (by
    rw [(e.lift_label law H (x*y)).choose_spec,map_mul e.labels,
      (e.lift_label law H x).choose_spec,(e.lift_label law H y).choose_spec,map_mul])

theorem label_at (x : T) : e.labels (e.labelMap H law x) = H.ext.q x :=
  (e.lift_label law H x).choose_spec

def operators (law : AbelianLaws d) :
    ThetaOperators k (U.space (n • R.bundle)) T ((J) → Y) where
  E := {
    scalar := H.ext.scalar
    inj := H.ext.inj
    central := H.ext.central
    q := e.labelMap H law
    exactness x := by rw [← H.ext.exactness,← e.inj.eq_iff,e.label_at,map_one] }
  onto v := by
    obtain ⟨t,h⟩ := (H.image _).mp ((e.image_labels law _).mpr ⟨v,rfl⟩)
    exact ⟨t,e.inj ((e.label_at law H t).trans h)⟩
  op := H.op
  scalar := H.scalar

theorem operator_at (x : T) :
    e.labels ((e.operators H law).E.q x) = H.ext.q x := e.label_at law H x

theorem operator_perfect (law : AbelianLaws d)
    (perfect : ∀ t : T, (∀ u : T, Commute t u) → H.ext.q t = 1) (t : T)
    (central : ∀ u, Commute t u) : (e.operators H law).E.q t = 1 := by
  apply e.inj
  rw [e.operator_at,map_one,perfect t central]

end Torsion
end ProductModel
end
end ACSP.Arithmetic.Dihedral
