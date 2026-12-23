import ACSP.DihedralEntriesLinear
import ACSP.DihedralMatrixTrace
import ACSP.DihedralTraceAtSplit

/-! # Trace of a change in the action supported at a single place -/
namespace ACSP.Arithmetic.Dihedral
open NumberField IsDedekindDomain Hermitian Hermitian.QuaternionModel Hermitian.Trace
open Hermitian.ScalarPoints.Equations
open scoped NumberField.AdeleRing TensorProduct
noncomputable section
variable {F D E I J : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra ℚ D] [DivisionRing E] [StarRing E] [Algebra F E]
    {R : QuaternionModel ℚ D} {B : QuaternionModel F E}
    [Fintype I] [Fintype J] (M : BaseChange R B)
    (u : (J → D) →+ (I → E)) (v : (I → E) →+ (J → D))
    (linU : ∀ a : D, ∀ z, u (a • z) = embed M a • u z)
    (linV : ∀ a : D, ∀ z, v (embed M a • z) = a • v z)
    (proj : ∀ x, u (v x) = x)

open Picard.Sim.Away.Quadratic Picard.Sim.Away.Local
variable [DecidableEq I]

def realTraceMap (I K : Type) [Fintype I] [AddCommMonoid K] : (Vars I → K) →+ K where
  toFun := realTrace
  map_zero' := by simp [realTrace]
  map_add' := by intro x y; simp [realTrace,Finset.sum_add_distrib]

include linU linV proj in
theorem adelic_real_trace (z : Vars I → 𝔸ᶠ[F]) :
    realTrace (extendEntries (changeEntries B R u v) z) =
      extendScalar (Algebra.trace ℚ F) (realTrace z) := by
  let L := changeEntries B R u v
  let f := (realTraceMap J 𝔸ᶠ[ℚ]).comp (adelicEntries L)
  let g := (extendScalar (Algebra.trace ℚ F)).comp (realTraceMap I 𝔸ᶠ[F])
  suffices h : f = g from DFunLike.congr_fun h z
  apply entries_ext
  · intro s y
    change realTrace (extendEntries L _) = s * realTrace (extendEntries L y)
    simp only [realTrace,extendEntries_linear,Finset.mul_sum]
  · intro s y
    change extendScalar (Algebra.trace ℚ F) (realTrace (fun i => adelicScalar F s * y i)) = s * extendScalar (Algebra.trace ℚ F) (realTrace y)
    rw [← extendScalar_linear]
    simp only [realTrace,Finset.mul_sum]
  intro y
  change realTrace (extendEntries L (fun i => algebraMap F 𝔸ᶠ[F] (y i))) =
    extendScalar (Algebra.trace ℚ F) (realTrace (fun i => algebraMap F 𝔸ᶠ[F] (y i)))
  simp only [realTrace,extendEntries_diagonal,← map_sum,extendScalar_diagonal]
  exact congrArg (algebraMap ℚ 𝔸ᶠ[ℚ]) (realTrace_change M u v linU linV proj y)

include linU linV proj in
theorem single_real_trace {t : ℕ} [Fact t.Prime] (σ : F →+* ℚ_[t])
    (z : Vars I → 𝔸ᶠ[F])
    (supp : ∀ q, q ≠ Auxiliary.EmbeddingPrime.place σ → ∀ i, z i q = 0) :
    let p := Auxiliary.EmbeddingPrime.place σ
    liftScalar p (evalAt (p.under (𝓞 ℚ)) (realTrace (extendEntries (changeEntries B R u v) z))) =
      evalAt p (realTrace z) := by
  intro p
  rw [adelic_real_trace M u v linU linV proj]
  apply trace_at_split σ
  intro q h
  change evalAt q (realTrace z) = 0
  rw [realTrace,map_sum]
  exact Finset.sum_eq_zero fun i _ => supp q h _

end
end ACSP.Arithmetic.Dihedral
