import ACSP.HamiltonSplitting
import ACSP.LargeReflection
import ACSP.ReflectionRoot

/-!
# Symplectic coordinates and the point reflection

A change of scale on one half of the coordinates allows for the
inverse different. This change commutes with the signs on the planes.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

namespace HamiltonSplit

variable {P I : Type} [Field P] [Fintype I] [DecidableEq I]

theorem change_torus (c : Pˣ) (a : I → Pˣ) :
    change c (levi (gramMatrix a)) = levi (gramMatrix a) := by
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  let g := levi (gramMatrix a)
  change act (change c g) _ = act g _
  generalize (Pi.single i 1 : Vec I P) = x
  rw [← back c x,change_act]
  funext j
  cases j with
  | inl j =>
    change c.val * act (levi (gramMatrix a)) _ (.inl j) = _
    unfold g
    rw [torus_left,torus_left,mul_left_comm]
    rfl
  | inr j =>
    change act (levi (gramMatrix a)) _ (.inr j) = _
    unfold g
    rw [torus_right,torus_right]
    rfl

theorem sign_matrix (i : I) :
    let A := ReflectionRoot.first (P := P) i - (1 - ReflectionRoot.first i)
    (levi (gramMatrix (Place.signs P i))).val = fromBlocks A 0 0 A := by
  intro A
  change fromBlocks (gramMatrix (Place.signs P i)).val 0 0
    (gramMatrix (Place.signs P i)).invᵀ = _
  have l : (gramMatrix (Place.signs P i)).val = A := by
    ext j k
    simp only [A,gramMatrix,diagonal_apply,Matrix.sub_apply,Matrix.one_apply,ReflectionRoot.first,
      Pi.single_apply,Place.signs]
    split_ifs <;> simp_all
  have r : (gramMatrix (Place.signs P i)).invᵀ = (gramMatrix (Place.signs P i)).val := by
    simp only [gramMatrix,diagonal_transpose]
    congr 1
    funext j
    by_cases e : j = i <;> simp [Place.signs,e]
  rw [r,l]

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "σ" => algebraMap F (v.adicCompletion F)

variable (S : Integral B v) (d : I → Fˣ)
local notation "a" => localDiagonal d σ
local notation "C" => B.localModel σ

private theorem cont {K : Type} [NontriviallyNormedField K] [CompleteSpace K] {b e : K}
    (δ : ℍ[K,b,e] ≃ₐ[K] Two K) : Continuous δ ∧ Continuous δ.symm :=
  ⟨δ.toLinearEquiv.toContinuousLinearEquiv.continuous,
    δ.symm.toLinearEquiv.toContinuousLinearEquiv.continuous⟩

def Integral.chart (c : (Kᵥ)ˣ) : GroupSp I Kᵥ ≃ₜ* FiniteIsometries.points B d v :=
  (similitude c).trans (LocalIsometry.splitChart C a S.δ S.adj
    (cont S.δ).1 (cont S.δ).2)

theorem Integral.standard (c : (Kᵥ)ˣ) (hc : c.val ∈ Oᵥ) (hi : c.inv ∈ Oᵥ)
    (units : ∀ i, ((a) i).val ∈ Oᵥ ∧ ((a) i).inv ∈ Oᵥ) (g : GroupSp I Kᵥ) :
    S.chart d c g ∈ FiniteIsometries.integral B d v ↔ ∀ i j, g.val i j ∈ Oᵥ :=
  (LocalIsometry.split_stabilizer C a S.δ S.adj (Oᵥ).toSubring
    (IntegralCoefficients.lattice B v) units S.order (change c g)).trans
    (change_integral (Oᵥ).toSubring c hc hi g)

theorem Integral.point [CharZero D] (c : (Kᵥ)ˣ) (i : I) :
    S.chart d c (levi (gramMatrix (Place.signs Kᵥ i))) =
      (FiniteIsometries.factors B d).loc v (B.pointAt d i) := by
  apply ((FiniteIsometries.factors B d).model v).injective
  rw [IsometryFactors.loc_apply]
  change ((C).standardRows (a) S.δ S.adj).equiv (change c (levi _)) = _
  rw [change_torus]
  symm
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply (Pi.basisFun (B.Local σ) I).ext
  intro j
  let b := Pi.basisFun (B.Local σ) I
  change (B.localGroup d σ (B.pointAt d i)).val (b j) = _
  rw [show b j = _ from (basis_map (B.toLocal σ) j).symm,localGroup,extendGroup_point,
    pointAt,Form.point_apply]
  by_cases e : j = i
  · subst j
    rw [Form.flip_self (B.norm_axis_ne d i),basis_map]
    exact ((B.localModel σ).torus_fixes (localDiagonal d σ) S.δ S.adj (Place.signs Kᵥ i)
      (i := i) (by simp [Place.signs])).symm
  rw [Form.flip_perp (by rw [pair_axis]; simp [Pi.basisFun_apply,Ne.symm e])]
  have neg : B.toLocal σ ∘ (-Pi.basisFun D I j) = -b j := by
    rw [show b j = _ from (basis_map (B.toLocal σ) j).symm]
    funext k
    simp
  rw [neg,basis_map]
  exact ((B.localModel σ).torus_negates (localDiagonal d σ) S.δ S.adj (Place.signs Kᵥ i)
    (i := j) (by simp [Place.signs,e])).symm

end HamiltonSplit
end
end ACSP.Arithmetic
