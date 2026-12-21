import ACSP.UnaryTwists
import ACSP.WeilInput

/-!
# Reducing the definite input to the levels and the Hecke comparison

The pair of representations, the common test vector and its
translates are constructed from the three-variable model.
-/
namespace ACSP.Sp.ThreeVariables
open ClassSet Axis OddDivision
noncomputable section
variable {P k : Type} [Field P] [Field k] [TopologicalSpace P] [IsTopologicalRing P]
    [NeZero (2:P)] [LocallyCompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    {ψ : P → kˣ} {c : P} (M : ThreeVariables ψ c)
    (D : CharacterData ψ) (nc : c ≠ 0)
    {a : Line.SL P →* GroupSp (Fin 3) P} (ha : ActsOnPair 2 a)
    {A T N : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group T] [TopologicalSpace T] [CommGroup N] {ν : A →* N} {Γ : Subgroup A}
    {Δ : Subgroup T} {e : T →* A} {i : Line.SL P →* T} {u : T}

def definite (D : CharacterData ψ) (nc : c ≠ 0) (ha : ActsOnPair 2 a)
    (cl : IsClopen (D.O : Set P)) (triv : ∀ x ∈ D.O, ψ x = 1) (half : (2:P)⁻¹ ∈ D.O)
    (d : Pˣ) (ns : ¬IsSquare d.val) (ε : A → Bool) (sgn : Sign e Γ ε)
    (level : Levels k ν e i u Γ Δ (Line.integral D.O (Units.mk0 c nc)) ε (Line.signs d)) :
    Definite P ν Γ Δ e i u (M.unary D nc ha) := by
  let _ := D.compact
  let y := Line.ball k D.O cl
  have supp (x : P) (h : y.val x ≠ 0) : x ∈ D.O :=
    by_contra fun off => h (Line.ball_off D.O cl off)
  refine { ε := ε
           sgn := sgn
           H := Line.integral D.O (Units.mk0 c nc)
           θ := Line.signs d
           levels := level
           pair := M.marked D nc ha d ns
           nz := ?_
           lc := fun f => f.property.1
           even := fun f => f.property.2.2.1
           φ := y
           ball := ?_
           origin := ?_
           dilate := ?_ }
  · exact mul_ne_zero one_ne_zero nc
  · exact M.spherical (c := Units.mk0 c nc) D ha triv half y supp (Line.ball_period D.O cl)
  · exact (Line.ball_on D.O cl D.O.zero_mem).trans_ne one_ne_zero
  intro r nr
  let b := Line.diag (Units.mk0 r nr)
  refine ⟨(Line.signs d false).symm b,1,one_ne_zero,fun x => ?_⟩
  change (M.unary D nc ha (Line.signs d false ((Line.signs d false).symm b)) y).val x =
    1 * y.val (r*x)
  rw [MulEquiv.apply_symm_apply,one_mul]
  exact M.unary_diag D nc ha _ _ _

end
end ACSP.Sp.ThreeVariables

namespace ACSP.OddDivision
open Sp Picard ClassSet
variable {ℓ t : ℕ} [Fact ℓ.Prime] [Fact t.Prime] (p : Parameters (Coeff ℓ) t)

theorem integral_clopen : IsClopen (p.D.O : Set ℚ_[t]) := by
  have eq : (p.D.O : Set ℚ_[t]) = Metric.closedBall 0 1 := by
    ext x
    rw [Metric.mem_closedBall,dist_zero_right]
    exact PadicInt.mem_subring_iff t
  rw [eq]
  exact IsUltrametricDist.isClopen_closedBall _ one_ne_zero

theorem half_integral (gt : 3 < t) : (2:ℚ_[t])⁻¹ ∈ p.D.O := by
  have ct := (Fact.out : t.Prime).coprime_iff_not_dvd.mpr
    (show ¬t ∣ 2 from Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have norm : ‖(2:ℚ_[t])‖ = 1 := by simpa using Padic.norm_natCast_eq_one_iff.mpr ct
  apply (PadicInt.mem_subring_iff t).mpr
  rw [norm_inv,norm,inv_one]

end ACSP.OddDivision
