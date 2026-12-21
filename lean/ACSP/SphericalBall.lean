import ACSP.AxisPeriod
import ACSP.OneBall

/-!
# The relations of the spherical vector on the axis

Only three kinds of integral elements are used. The upper shears
and Weyl interchange on the last pair give the support and period.
Simultaneous negation on the other two pairs identifies opposite
slices. A nonzero vector forces the normalized parameter to be a unit.
-/
namespace ACSP.Sp
open Matrix Shear Axis Line Weil Balls
noncomputable section
variable {P k : Type} [Field P] [Field k] [TopologicalSpace P]
    [IsTopologicalRing P] [NeZero (2:P)] [LocallyCompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P] {ψ : P → kˣ} {c : P}
    {a : SL P →* GroupSp (Fin 3) P}

def AxisFixed {V : Type} [AddCommGroup V] [Module k V] (O : Subring P)
    (a : SL P →* GroupSp (Fin 3) P) (μ : GroupSp (Fin 3) P →* V ≃ₗ[k] V) (x : V) : Prop :=
  (∀ u ∈ O, μ (a (Line.n u)) x = x) ∧ μ (a (weyl P)) x = x ∧
    μ (dilateOthers (-1:Pˣ)) x = x

namespace ThreeVariables
variable (M : ThreeVariables ψ c) (D : CharacterData ψ)
    (nc : c ≠ 0) (ha : ActsOnPair 2 a)
    (triv : ∀ u ∈ D.O, ψ u = 1)
    (norm : ∀ y, c*y^2 ∈ D.O ↔ y ∈ D.O)
    {f : Three k P} (fix : AxisFixed D.O a M.ω f)

omit [LocallyCompactSpace P] [T2Space P] [TotallyDisconnectedSpace P] in
include nc ha triv norm fix in
theorem unit_parameter (nz : f ≠ 0) : c⁻¹ ∈ D.O := by
  have supp := M.axis_support D ha (fun y => (norm y).mp) fix.1
  have ex : ∃ t z, f.val (t,z) ≠ 0 := by
    by_contra! zero
    exact nz (Subtype.ext (funext fun u => zero u.1 u.2))
  obtain ⟨t,z,h⟩ := ex
  have e := M.axis_period D nc ha triv supp fix.2.1
    (w := c⁻¹) (by rw [mul_inv_cancel₀ nc]; exact D.O.one_mem) t z
  have mem := D.O.sub_mem (supp _ _ (e.trans_ne h)) (supp t z h)
  simpa using mem

include nc ha triv norm fix in
theorem axis_ball (cl : IsClopen (D.O : Set P)) :
    let _ := D.compact
    satisfies (M.ω.comp a) f (M.unary D nc ha) (ball k D.O cl) := by
  let _ := D.compact
  let b := ball k D.O cl
  have int : c ∈ D.O := by simpa using (norm 1).mpr D.O.one_mem
  have supp := M.axis_support D ha (fun y => (norm y).mp) fix.1
  have val (t : P) (z : P × P) : f.val (t,z) = f.val (0,z) * b.val t := by
    by_cases h : t ∈ D.O
    · rw [show b.val t = 1 from ball_on D.O cl h,mul_one]
      simpa using M.axis_period D nc ha triv supp fix.2.1 (D.O.mul_mem int h) 0 z
    rw [show b.val t = 0 from ball_off D.O cl h,mul_zero]
    exact by_contra fun nz => h (supp t z nz)
  have neg (t : P) (z : P × P) : f.val (t,-z) = f.val (t,z) := by
    have e := M.dilation (-1) f t z
    rw [fix.2.2] at e
    simpa using e.symm
  have moved (g : SL P) (t : P) (z : P × P) :
      (M.ω (a g) f).val (t,z) = f.val (0,z) * (M.unary D nc ha g b).val t := by
    have e := M.same_slices D nc ha g f z (f.val (0,z) • b)
      (fun u => val u z) (fun u => (neg u z).trans (val u z)) t
    rw [map_smul] at e
    exact e
  intro _ s r zero
  apply Subtype.ext
  funext ⟨t,z⟩
  have e := congrArg (fun y : EvenSpace k P => y.val t) zero
  change (∑ g ∈ s, r g • M.ω (a g) f).val (t,z) = 0
  rw [Submodule.coe_sum,Finset.sum_apply]
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,moved]
  simp_rw [mul_left_comm _ (f.val (0,z)),← Finset.mul_sum]
  have van : ∑ g ∈ s, r g * (M.unary D nc ha g b).val t = 0 := by
    simpa only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,
      Pi.smul_apply,smul_eq_mul,Submodule.coe_zero,Pi.zero_apply] using e
  rw [van,mul_zero]

end ThreeVariables
end
end ACSP.Sp
