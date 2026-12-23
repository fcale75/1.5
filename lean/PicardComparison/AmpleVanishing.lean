import SerreDiagram
import UniformSections
import HighVanishing

/-! # Serre vanishing for powers of an ample line bundle

First choose a common multiple with an affine cover by its sections.
For each residue class the same cover trivializes the initial line.
The finite cohomological dimension gives a uniform bound in the degree.
-/
namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem FiniteDegree
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {k : Type} [Field k] [CharP k 2]
    {A : Type} [AddCommGroup A]

namespace Finiteness
variable {Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral Z]

theorem ample_high (p : Z ⟶ Spec (CommRingCat.of k)) [IsProper p]
    (P : PicardSystem Z A) (a : A) (amp : ample (P.rep a)) (n : ℕ) :
    ∀ᶠ m : ℕ in atTop, Subsingleton (sheafCohomology (P.rep (m • a)) (n+1)) := by
  have := QuasiCompact.compactSpace_of_compactSpace p
  have : Z.IsSeparated := by
    rw [Scheme.isSeparated_iff,← terminal.comp_from p]
    infer_instance
  obtain ⟨N,pos,ι,_,⟨o⟩,⟨D⟩⟩ := uniform_line_cover amp (P.line a)
  have all : ∀ᶠ j : ℕ in atTop, ∀ r : Fin N,
      Subsingleton (sheafCohomology (P.rep (j • (N • a) + (r.val+1) • a)) (n+1)) := by
    apply eventually_all.mpr
    intro r
    obtain ⟨C⟩ := cover_power D (r.val+1) (by omega)
    exact eventually_atTop.2 (LineCover.high P _ _ C o p n)
  obtain ⟨j,hj⟩ := eventually_atTop.1 all
  filter_upwards [eventually_ge_atTop (N*j+1)] with m hm
  let r : Fin N := ⟨(m-1)%N,Nat.mod_lt _ pos⟩
  have le : j ≤ (m-1)/N := (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm]; omega)
  have h := hj _ le r
  have e : (m-1)/N * N + (r.val+1) = m := by
    rw [Nat.mul_comm,← Nat.add_assoc]
    change N * ((m-1)/N) + (m-1)%N + 1 = m
    rw [Nat.div_add_mod]; omega
  rwa [smul_smul,← add_smul,e] at h

end Finiteness

namespace Euler
variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]

theorem serre_vanishing (P : PicardSystem X.left A) (a : A) (amp : ample (P.rep a)) :
    high_vanishing P a := by
  have all : ∀ᶠ m : ℕ in atTop, ∀ i : Fin (numericalDimension X),
      Subsingleton (sheafCohomology (P.rep (m • a)) (i.val+1)) :=
    eventually_all.mpr fun i => Finiteness.ample_high X.hom P a amp i.val
  filter_upwards [all] with m hm
  intro i hi
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  by_cases h : n < numericalDimension X
  · exact hm ⟨n,h⟩
  exact Snapper.above_dimension (X := X) (P.line _) _ (by omega)

end Euler
end
end ACSP.Polarization
#print axioms ACSP.Polarization.Finiteness.ample_high
#print axioms ACSP.Polarization.Euler.serre_vanishing
