import ACSP.HurwitzHeckeMatch
import ACSP.HurwitzHeckeAtLevel
import ACSP.HurwitzProjectiveFirst

/-! The two-generator projective lattice and its two reductions. -/
namespace ACSP.Hurwitz.Arithmetic.LocalOrder
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain HeightOneSpectrum
open ACSP.Arithmetic Topology Filter
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable (v : HeightOneSpectrum (𝓞 ℚ))
local notation "Kᵥ" => v.adicCompletion ℚ
local notation "Oᵥ" => v.adicCompletionIntegers ℚ
local notation "Dᵥ" => hamilton.completed v
local notation "ι" => scalarMap v
open FiniteIsometries
local notation "F₀" => factors hamilton signature
local notation "L₀" => groups hamilton signature
local notation "δ₀" => diagonal hamilton signature
local notation "G₀" => Form.group (hamilton.hermitian signature)
open Words Sp FiniteModel LevelSpace
open groupCohomology OddDivision

open ACSP.Hurwitz.Hecke Sp.Parameter.Depth
set_option maxHeartbeats 4200000

def planeData (cover : HoroballCover) : LatticeData (δ₀) box.level Linear where
  rational := toPlane
  injective := toPlane_injective
  localMap := integralMap
  agree _ := rfl
  integral x hx := by
    have h : x ∈ ACSP.Arithmetic.lattice (δ₀) box.level := hx
    rw [integral_lattice] at h
    exact h
  dense := integral_dense strong_plane
  compact := box.level_compact
  project := liftWords cover
  onto := lift_words_onto cover
  central l hl b := by
    apply rowMatrix_injective
    rw [rowMatrix_mul,rowMatrix_mul,toPlane_rows]
    rcases (lift_words_one cover l).mp hl with h|h
    · rw [h,asRows_one,mul_one,one_mul]
    have neg : asRows (-1) = -1 := by
      have h' : asRows (-1) = -(asRows 1) := by simp [asRows]
      rw [h',asRows_one]
    rw [h,neg,mul_neg,neg_mul,mul_one,one_mul]

theorem close_residue (e : ℚ_[2] ≃+* v.adicCompletion ℚ) (cover : HoroballCover)
    (z : BinaryClosure) (root : z^2+z+1 = 0) (g : Linear)
    (h : localMap v g ∈ closeToOne v e) :
    ResiduePencil.matrix z root (liftWords cover g) = 1 := by
  change ResiduePencil.reduction z root (wordMap (liftWords cover g)) = 1
  rw [recover_linear]
  obtain ⟨A,eq⟩ := close_matrix v e g h
  have a := congrArg (residueOrder z root).mapMatrix eq
  rw [map_sub,map_one,map_add] at a
  change (residueOrder z root).mapMatrix (integralPart g) = 1
  apply sub_eq_zero.mp
  refine a.trans ?_
  apply Matrix.ext
  intro i j
  exact CharTwo.add_self_eq_zero _

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {N : Subgroup H}
    {R : Reduction N G} {C : CentralQuotient (ZMod p) G}
    (lift : LinearLift R C) (S : Splitting (ZMod p))

theorem close_odd (large : 2 < p) (red : ∀ x, (lift.r x).val = S.six x)
    (e : ℚ_[p] ≃+* (primeAt p).adicCompletion ℚ) (g : Linear)
    (h : localMap (primeAt p) g ∈ closeToOne (primeAt p) e) : lift.r g = 1 := by
  obtain ⟨f,ct,rev⟩ := primeAt_field p
  let c := Nonempty.some (hamilton_integral (primeAt p) (primeAt_odd p large))
  have t := order_congruence p c large 1 g
  rw [linear_principal (primeAt p) f ct rev c (primeAt_odd p large) lift S red,
    pow_one,rows_congruent] at t
  apply t.mpr
  intro i j
  obtain ⟨y,hy,eq⟩ := close_divides _ e g h i j
  exact ⟨y,hy,by rw [nsmul_eq_mul,eq]⟩

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
