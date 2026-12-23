import OriginExternal
import SplitCoordinate
import ACSP.AmpleCubicData

/-! # Euler characteristic of the product of origin line bundles

The empty product is treated by multiplying by the curve. In the
induction step Künneth is only needed for high positive powers.
-/
namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj MonoidalCategory
open Arithmetic.HamiltonSplit TateQuotient CurveMap FiniteDegree
open Inversion HamiltonCurve ProjectivePair.Cech LocalFrameMap PicardSystem Snapper Euler
noncomputable section
open scoped Classical
set_option maxHeartbeats 4200000
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
local notation "Var" => Over (Spec (CommRingCat.of k))

open Filter Polynomial

def IndexOnPowers (E : Var) : Prop :=
  ∀ (Y : Var) [GrpObj Y] [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left],
    isPower E Y → HasAmple Y → SymmetricIndex Y

variable {E : Over (Spec (CommRingCat.of k))} [GrpObj E] [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    {u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)} {C : Type} [AddCommGroup C]
    {R : PicardSystem E.left C} (O : OriginClass u R)
    (pol : (invariants k).principal (X := E) (R.rep O.base))
    (ie : SymmetricIndex E) (unit : chi R O.base ^ 2 = 1)

include pol ie unit in
theorem empty_origin {J : Type} [Fintype J] [IsEmpty J]
    {Y : Var} [GrpObj Y] [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]
    {A : Type} [AddCommGroup A] (Q : PicardSystem Y.left A) (p : J → (Y ⟶ E))
    (l : IsLimit (Fan.mk (f := fun _ : J => E) Y p)) : chi Q 0 = 1 := by
  have dim : numericalDimension Y = 0 := by
    exact (group_power_dimension E p l).trans (by rw [Fintype.card_eq_zero,zero_mul])
  have nz : chi R O.base ≠ 0 := by intro z; rw [z] at unit; norm_num at unit
  obtain ⟨q,hq⟩ := euler_line (P := R) ⟨_,pol.1⟩ O.base 0
  have nq : q ≠ 0 := by
    intro z
    have e := hq 1
    rw [z,eval_zero,one_smul,add_zero] at e
    exact nz (Int.cast_eq_zero.mp e.symm)
  obtain ⟨n,van,ne,_⟩ := ((index_vanishing R ie _ pol.1 nz).and (large_twist nq)).exists
  rw [hq,add_zero] at ne
  have nx := mt Int.cast_eq_zero.mpr ne
  have eq := chi_external R R Q (𝟙 E) 1 (empty_fan p l 1) (n • O.base) 0
    (fun j => van (j+1) (by omega))
    (fun j => above_dimension (X := Y) (Q.line 0) (j+1) (by omega))
  rw [map_zero,add_zero,Over.id_left,R.pull_id] at eq
  exact mul_left_cancel₀ nx (eq.symm.trans (_root_.mul_one _).symm)

def originUnit (J : Type) [Fintype J] : Prop :=
    ∀ {Y : Var} [GrpObj Y] [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]
      {A : Type} [AddCommGroup A] (Q : PicardSystem Y.left A)
      (p : J → (Y ⟶ E)) [∀ j, IsMonHom (p j)],
      IsLimit (Fan.mk (f := fun _ : J => E) Y p) → chi Q (powerOrigin O Q p) ^ 2 = 1

include pol ie unit in
theorem origin_product (idx : IndexOnPowers E) (models : integralPowers E)
    (J : Type) [Fintype J] :
    originUnit O J := by
  refine Fintype.induction_empty_option (P := originUnit O) ?_ ?_ ?_ J
  · intro I J _ e ih
    let _ := Fintype.ofEquiv J e.symm
    intro Y _ _ _ A _ Q p _ l
    have eq := ih Q (fun i => p (e i)) (reindex_fan p e l)
    unfold powerOrigin at eq ⊢
    rwa [Equiv.sum_comp e (fun j => R.pullClass Q (p j).left O.base)] at eq
  ·
    intro Y _ _ _ A _ Q p _ l
    simp [powerOrigin,empty_origin O pol ie unit Q p l]
  · intro I _ ih Y _ _ _ A _ Q p _ l
    obtain ⟨X,_,_,_,r,_,⟨h⟩⟩ := models I
    obtain ⟨B,_,⟨W⟩⟩ := LineHom.picardGroupFunctor.classes X.left
    have px : (invariants k).principal (X := X) (W.rep (powerOrigin O W r)) :=
      (product r h).principal R W O.base pol
    have py : (invariants k).principal (X := Y) (Q.rep (powerOrigin O Q p)) :=
      (product p l).principal R Q O.base pol
    have ux := ih W r h
    have nx : chi W (powerOrigin O W r) ≠ 0 := by intro z; rw [z] at ux; norm_num at ux
    have ne : chi R O.base ≠ 0 := by intro z; rw [z] at unit; norm_num at unit
    obtain ⟨v,hv,sq⟩ := split_coordinate r h p l
    have eq : powerOrigin O Q p =
        R.pullClass Q (p none).left O.base + W.pullClass Q v.left (powerOrigin O W r) := by
      rw [powerOrigin,Fintype.sum_option,powerOrigin,map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [← R.pull_comp W Q,← hv,Over.comp_left]
    rw [eq,chi_external_ample R Q W _ _ sq _ _ pol.1 px.1 ⟨_,py.1⟩ ie
      (idx X ⟨I,inferInstance,r,⟨h⟩⟩ ⟨_,px.1⟩) ne nx,mul_pow,unit,ux,_root_.one_mul]

end
end ACSP.Polarization
#print axioms ACSP.Polarization.origin_product
