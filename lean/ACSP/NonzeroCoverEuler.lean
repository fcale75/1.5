import ACSP.ClassicalPolarization
import ACSP.SymmetricClassDescent

/-! # A descended multiple with nonzero Euler characteristic -/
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

open Inversion.Index

theorem nonzero_progression (p : Polynomial ℝ) (one : p.eval 1 ≠ 0) (m : ℕ) (pos : 0 < m) :
    ∃ n : ℕ, p.eval ((n*m : ℕ) : ℝ) ≠ 0 := by
  by_contra! h
  have inj : Function.Injective (fun n : ℕ => ((n*m : ℕ) : ℝ)) :=
    fun _ _ eq => Nat.eq_of_mul_eq_mul_right pos (Nat.cast_injective eq)
  have zero : p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective inj).mono ?_
    rintro _ ⟨n,rfl⟩
    simp only [Set.mem_ofPred_eq,Polynomial.eval_zero,h]
  simp [zero] at one

omit [AlgebraicGeometry.IsIntegral Y.left] in
theorem DualVariety.nonzero_pull (D : DualVariety P S) (Q : PicardSystem Y.left B)
    (coh : ClassicalCohomology X) (h : A) (pr : (invariants k).principal (X := X) (P.rep h))
    (sym : P.pullClass P (inverseMap X) h = h)
    (f : X ⟶ Y) [IsFinite f.left] [Etale f.left] [Surjective f.left] :
    ∃ b : B, coherentEuler X.hom (numericalDimension X) (P.rep (Q.pullClass P f.left b)) ≠ 0 := by
  have := PrimeProduct.commutes X 2
  obtain ⟨m,pos,b,pull⟩ := descends_multiple P Q S.double S.triple
    (S.universal.faces P S.double S.triple) f h sym
  obtain ⟨p,hp⟩ := coh.polynomial P h pr.1 0
  have one : p.eval 1 ≠ 0 := by
    have := D.principal_iso h pr
    have : IsIso (D.polar h).left := (Over.forget _).map_isIso (D.polar h)
    have rr := coh.rr P S D h
    rw [degree_iso,Nat.cast_one] at rr
    have e := hp 1
    rw [Nat.cast_one,one_smul,add_zero] at e
    rw [e,Ne,Int.cast_eq_zero]
    intro z
    rw [z] at rr
    norm_num at rr
  obtain ⟨n,ne⟩ := nonzero_progression p one m pos
  rw [hp,add_zero,Ne,Int.cast_eq_zero] at ne
  exact ⟨n • b, by rw [map_nsmul,pull,smul_smul]; exact ne⟩

end
end ACSP.Polarization
