import ACSP.DeckClassInjection
import ACSP.DeckTateLevels

/-! # Vanishing on all the local Tate modules detects a trivial line bundle -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Hermitian Module Topology NumberField IsDedekindDomain Filter Inversion Sp Sp.Parameter
open HamiltonCurve PrimeTate
open AlgebraicGeometry CategoryTheory MonObj Inversion.ProjectivePair.Cech
open Inversion.ProjectivePair.Cech.OddCohomology
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F I J k X : Type} [Field F] [NumberField F] [Fintype I]
    [Field k] [CharP k 2] [AddCommGroup X] {B : TatePower F I k J}
    (q : TateQuotient B X)
set_option maxHeartbeats 1800000

variable {A : Over (Spec (CommRingCat.of k))} [GrpObj A]
    (u : Multiplicative X ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ A))

open LocalFrameMap
variable [IsCommMonObj A] [IsProper A.hom] [AlgebraicGeometry.IsIntegral A.left]
    [IsAlgClosed k] {P : Type} [AddCommGroup P] (R : PicardSystem A.left P)

theorem stable_trivial (et : oddEtale A) (j : OddIndex) (a : R.killedClasses j)
    (h : ∀ v z, q.stable u v z (R.rep a.val) 0) : a.val = 0 := by
  let χ := PicardSystem.classCharacter u R j a
  let d (v : OddPlace F) (z : standardGroup (I := I) v) : killedBy X j.n :=
    ⟨q.divided v z j,q.divided_killed v z j⟩
  have hd (v : OddPlace F) (z : standardGroup (I := I) v) : χ (d v z) = 0 :=
    Additive.toMul.injective (stable.compare q u v z (h v z)
      (PicardSystem.classCharacter_value u R j a (d v z)))
  suffices χ = 0 from congrArg Subtype.val
    (PicardSystem.classCharacter_injective u R j et (this.trans (map_zero _).symm))
  apply AddMonoidHom.ext
  intro x
  obtain ⟨s,y,hy,e⟩ := q.decompose j.n j.odd x.val x.property
  let z (v : s) : standardGroup (I := I) v.val := ⟨_,hy v.val v.property⟩
  have eq : x = ∑ v : s, d v.val (z v) := by
    apply Subtype.ext
    change x.val = (killedBy X j.n).subtype _
    rw [map_sum,e,← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro v _
    change q.component v.val (y v.val) =
      q.component v.val ((j.n:FieldAt v.val)⁻¹ • (j.n • y v.val))
    rw [← Nat.cast_smul_eq_nsmul (FieldAt v.val),inv_smul_smul₀ j.cast_ne]
  change χ x = 0
  rw [eq,map_sum]
  exact Finset.sum_eq_zero fun v _ => hd _ _

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
