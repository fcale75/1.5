import DoubleCopies
import DoubleFixed
import FilteredDescent
import CubicRR

/-! # Cohomology descent for composites of odd étale isogenies and double isogenies

A double isogeny need not admit a trace splitting. A self-extension
still detects both extreme degrees of nonzero cohomology.
-/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem FiniteDegree
open Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
local notation "Var" => Over (Spec (CommRingCat.of k))
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
variable {X E : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left] {A : Type} [AddCommGroup A]
    {P : PicardSystem X.left A} {S : PicardProducts X}

inductive IsogenyTower (X : Var) [GrpObj X] : (X ⟶ X) → Prop where
  | odd (f : X ⟶ X) [IsMonHom f] [IsFinite f.left] [Etale f.left] [Surjective f.left]
      (d : Odd (degree f.left)) : IsogenyTower X f
  | double (f : X ⟶ X) [IsMonHom f] (d : degree f.left = 2) : IsogenyTower X f
  | comp {f g : X ⟶ X} (a : IsogenyTower X f) (b : IsogenyTower X g) : IsogenyTower X (f ≫ g)

omit [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] in
theorem IsogenyTower.cover {f : X ⟶ X} (law : IsogenyTower X f) :
    IsMonHom f ∧ IsFinite f.left ∧ Flat f.left ∧ Surjective f.left := by
  induction law with
  | odd => exact ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩
  | double f d =>
    obtain ⟨_,_,_,_⟩ := of_nonzero (show degree f.left ≠ 0 by omega)
    exact ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩
  | comp _ _ a b =>
    obtain ⟨_,_,_,_⟩ := a
    obtain ⟨_,_,_,_⟩ := b
    rw [Over.comp_left]
    exact ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩

theorem IsogenyTower.descend {f : X ⟶ X} (law : IsogenyTower X f) (D : DualVariety P S)
    (h : A) (pr : (invariants k).principal (X := X) (P.rep h))
    (two : ∀ x : pt ⟶ X, x*x = 1 → x = 1) (a : A) (q : ℕ)
    (up : ∀ i, i ≠ q → Subsingleton (sheafCohomology (P.rep (P.pullClass P f.left a)) i)) :
    ∀ i, i ≠ q → Subsingleton (sheafCohomology (P.rep a) i) := by
  induction law generalizing a with
  | odd f d => exact fun i ne => trace_descent f d P P a i (up i ne)
  | double f d =>
    obtain ⟨_,_,_,_⟩ := of_nonzero (show degree f.left ≠ 0 by omega)
    obtain ⟨i⟩ := DoubleCover.trivial_quotient D h pr two f d
    exact filtered_descent P P f a (DoubleCover.copies f.left i (P.line a)) q up
  | @comp f g _ _ ih jh =>
    apply jh a
    apply ih (P.pullClass P g.left a)
    rw [← P.pull_comp P P,← Over.comp_left]
    exact up

theorem tower_power [GrpObj E] [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    {u : Multiplicative (Points k) ≃* (pt ⟶ E)} {C : Type} [AddCommGroup C]
    {R : PicardSystem E.left C} (O : OriginClass u R)
    (pol : (invariants k).principal (X := E) (R.rep O.base))
    (pow : isPower E X) (D : DualVariety P S) (f : X ⟶ X) (law : IsogenyTower X f)
    (a : A) (q : ℕ)
    (up : ∀ i, i ≠ q → Subsingleton (sheafCohomology (P.rep (P.pullClass P f.left a)) i)) :
    ∀ i, i ≠ q → Subsingleton (sheafCohomology (P.rep a) i) := by
  obtain ⟨J,_,p,⟨pr⟩⟩ := pow
  obtain ⟨t,_,⟨lim⟩⟩ := translate_projections p pr
  have := PrimeProduct.commutes X 2
  have := PrimeProduct.commutes E 2
  have prX : (invariants k).principal (X := X) (P.rep (powerOrigin O P t)) :=
    (product t lim).principal R P O.base pol
  apply law.descend D _ prX _ a q up
  intro x eq
  apply Fan.IsLimit.hom_ext lim
  intro j
  change x ≫ t j = (1 : pt ⟶ X) ≫ t j
  rw [one_comp]
  have e := congrArg (fun y : pt ⟶ X => y ≫ t j) eq
  change (x * x) ≫ t j = (1 : pt ⟶ X) ≫ t j at e
  rw [mul_comp,one_comp] at e
  obtain ⟨b,hb⟩ := u.surjective (x ≫ t j)
  rw [← hb,← map_mul,← map_one u] at e
  have z : b.toAdd = 0 := HamiltonCurve.two _ (congrArg Multiplicative.toAdd (u.injective e))
  have zb : b = 1 := congrArg Multiplicative.ofAdd z
  rw [← hb,zb,map_one]

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.IsogenyTower.descend
#print axioms ACSP.Polarization.Snapper.tower_power
