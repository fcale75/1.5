import ACSP.DihedralLongRoot
import ACSP.DihedralPlaneApproximation
import ACSP.DenseIsometry
import ACSP.PlaneChart
import ACSP.BlockIntegral

/-! # The root in one factor of the finite adeles

The comparison between the completed quaternion algebra and the split
matrix model follows by density of rational isometries at this place.
-/
namespace ACSP.Arithmetic.IsometryFactors
open Hermitian Hermitian.QuaternionModel Sp Matrix Topology NumberField IsDedekindDomain
open Dihedral Kernel
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
noncomputable section
variable {F D I J : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [CharZero D] {B : QuaternionModel F D} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {d : I ⊕ J → Fˣ}
    {M N : LocalGroups (HeightOneSpectrum (𝓞 F))} {t : ℕ} [Fact t.Prime]
    (S : IsometryFactors B (d ∘ Sum.inl) M) (T : IsometryFactors B d N)
    (x : Place B ℚ_[t])

def splitPlace {a : I → Fˣ} (Q : IsometryFactors B a M) (x : Place B ℚ_[t]) :
    M.Place (GroupSp I ℚ_[t]) := ⟨x.prime,Q.chart x⟩

theorem block_chart (z : GroupSp I ℚ_[t]) :
    S.block T x.prime (S.chart x z) = T.chart x (x.splitBlock d z) := by
  have a := S.block_continuous T x.prime
  have b := (T.chart x).continuous.comp
    ((x.block_embedding d).continuous.comp (S.chart x).symm.continuous)
  have e := (S.loc_dense x.prime).equalizer a b (by
    funext g
    change S.block T x.prime (S.loc x.prime g) =
      T.chart x (x.splitBlock d ((S.chart x).symm (S.loc x.prime g)))
    rw [S.rational_block,← S.chart_rational x,
      ContinuousMulEquiv.symm_apply_apply,← x.splitMap_block,T.chart_rational])
  have h := congrFun e (S.chart x z)
  change S.block T x.prime (S.chart x z) =
    T.chart x (x.splitBlock d ((S.chart x).symm (S.chart x z))) at h
  rwa [ContinuousMulEquiv.symm_apply_apply] at h

theorem block_root (s : S.standard) (u : T.standard) (i : I)
    (g : SpecialLinearGroup (Fin 2) ℚ_[t]) :
    (S.inclusion T s u).hom ((S.splitPlace x).factor.incl (x.longRoot (d ∘ Sum.inl) i g)) =
      (T.splitPlace x).factor.incl (x.longRoot d (.inl i) g) := by
  change (S.inclusion T s u).hom ((M.factor x.prime).incl
    (S.chart x (x.longRoot (d ∘ Sum.inl) i g))) =
    (N.factor x.prime).incl (T.chart x (x.longRoot d (.inl i) g))
  rw [LocalGroups.Inclusion.single]
  exact congrArg (N.factor x.prime).incl ((S.block_chart T x _).trans
    (congrArg (T.chart x) (x.block_longRoot d i g)))

end
end ACSP.Arithmetic.IsometryFactors
