import ACSP.EtaleInputs

/-! # Pulling the principal class back along the reverse finite map -/
namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Arithmetic.HamiltonSplit TateQuotient CurveMap FiniteDegree
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000
variable {k : Type} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [GrpObj Y] {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {P : PicardSystem X.left A} {Q : PicardSystem Y.left B}
    {S : PicardProducts X} {T : PicardProducts Y}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
attribute [local instance] DualVariety.grp DualVariety.proper DualVariety.integral
  DualVariety.groupW PicardProducts.c PicardProducts.a
variable (D : DualVariety P S) (E : DualVariety Q T)
variable [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
variable [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]

open Inversion.Index OddCohomology

theorem ample_finite_pull {X Y : Scheme.{0}} (P : PicardSystem X A)
    (Q : PicardSystem Y B) (g : Y ⟶ X) [IsFinite g] (a : A) (amp : ample (P.rep a)) :
    ample (Q.rep (P.pullClass Q g a)) := by
  apply (ample_iff Q _).mpr
  intro y
  obtain ⟨n,pos,U,m,aff,s⟩ := (ample_iff P _).mp amp (g y)
  refine ⟨n,pos,_,m,aff.preimage g,?_⟩
  rw [← map_nsmul]
  exact s.pull Q g

omit [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [IsProper Y.hom]
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral Y.left] in
theorem finite_multiplication [IsCommMonObj X] {J : Type} [Fintype J]
    (p : J → (X ⟶ Y)) [∀ i, IsMonHom (p i)] (D : PowerDegree p)
    (eq : D.deg = (invariants k).degree) (n : ℕ) (hn : 0 < n) :
    IsFinite ((𝟙 X)^n : X ⟶ X).left := by
  have := power_hom (X := X) n
  have e := D.diagonal (fun _ => (n : ℤ)) ((𝟙 X)^n) (by
    intro j
    rw [pow_comp,Category.id_comp,zpow_natCast])
  rw [eq] at e
  have nz : (∏ _j : J, (n : ℤ)^2) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by
    intro i _
    positivity)
  apply (of_nonzero (f := ((𝟙 X)^n : X ⟶ X).left) ?_).1
  change (invariants k).degree ((𝟙 X)^n) ≠ 0
  intro z
  rw [z,Nat.cast_zero] at e
  exact nz e.symm

omit [AlgebraicGeometry.IsIntegral Y.left] in
theorem reverse_ample [IsCommMonObj X] (P : PicardSystem X.left A) (Q : PicardSystem Y.left B)
    (S : PicardProducts X) (h : A) (amp : ample (P.rep h))
    (sym : P.pullClass P (inverseMap X) h = h)
    (finite : ∀ n : ℕ, 0 < n → IsFinite ((𝟙 X)^n : X ⟶ X).left)
    (f : X ⟶ Y) [IsFinite f.left] [Etale f.left] [Surjective f.left] :
    ∃ (a : B) (d : ℕ), 0 < d ∧ ample (Q.rep a) ∧ Q.pullClass P f.left a = d • h := by
  obtain ⟨n,hn,g,fac⟩ := Rigidity.factor f
  have := proper_map g
  have : IsFinite (f.left ≫ g.left) := by rw [← Over.comp_left,fac]; exact finite n hn
  have := finite_right f.left g.left
  refine ⟨P.pullClass Q g.left h,n^2,pow_pos hn _,ample_finite_pull P Q g.left h amp,?_⟩
  rw [← P.pull_comp Q P,← Over.comp_left,fac]
  let cube := S.universal.faces P S.double S.triple
  exact (P.values S.double S.triple cube h).symmetric_class P.faithful
    (P.pullbacks S.double S.triple cube h) ((P.pull_iff P _ h h).mp sym) n

end
end ACSP.Polarization
