import ACSP.BallFrobenius
import ACSP.PerpendicularOrbit

/-!
# Integral invariance forces a ball in the last variable

The integral shears force support inside the integers after
normalization of the parameter c. Exchange the last pair to turn
this support condition into invariance under translations. The
calculation uses the two transverse slices at z and −z.
-/
namespace ACSP.Sp.ThreeVariables
open Matrix Shear Axis Line Weil Filter Topology
open scoped Matrix
noncomputable section
variable {P k : Type} [Field P] [Field k] [TopologicalSpace P]
    [IsTopologicalRing P] [NeZero (2:P)] {ψ : P → kˣ} {c : P}
    (M : ThreeVariables ψ c) {a : SL P →* GroupSp (Fin 3) P}
    (D : CharacterData ψ) (nc : c ≠ 0) (ha : ActsOnPair 2 a)
    {f : Three k P}

omit [IsTopologicalRing P] [NeZero (2:P)] in
theorem mixed_phase (r : P) (y : Three k P) (t : P) (z : P × P) :
    (M.ω (upper (Shear.row 0 2 r) (row_symmetric _ _ _)) y).val (t,z) =
      (ψ (2 * (c * (r*z.1)) * t) : k) * y.val (t,z) := by
  rw [M.shear]
  have sym : (point c (column P (t,z))).IsSymm := by
    ext i j
    simp only [point,transpose_apply,of_apply]
    ring
  rw [row_trace sym]
  change (ψ (r * (2 * (c * z.1 * t))) : k) * _ = _
  rw [show r * (2 * (c * z.1 * t)) = 2 * (c * (r*z.1)) * t by ring]

omit [IsTopologicalRing P] [NeZero (2:P)] in
include ha in
theorem axis_support (norm : ∀ y, c*y^2 ∈ D.O → y ∈ D.O)
    (up : ∀ r ∈ D.O, M.ω (a (Line.n r)) f = f)
    (y : P) (z : P × P) (nz : f.val (y,z) ≠ 0) : y ∈ D.O := by
  apply norm
  apply D.conductor
  intro r
  have e := congrArg (fun w : Three k P => w.val (y,z)) (up r.val r.property)
  rw [n_eq ha,M.shear,trace_mul_comm,trace_single_mul] at e
  apply Units.ext
  apply mul_right_cancel₀ nz
  rw [Units.val_one,one_mul,pow_two,mul_comm _ r.val,← mul_assoc c]
  exact e

include nc ha in
theorem period_at (triv : ∀ u ∈ D.O, ψ u = 1)
    (supp : ∀ y z, f.val (y,z) ≠ 0 → y ∈ D.O)
    (swap : M.ω (a (weyl P)) f = f) {w : P} (hw : c*w ∈ D.O)
    (t : P) (z : P × P) (nz : z.1 ≠ 0) : f.val (t+w,z) = f.val (t,z) := by
  let r := w / z.1
  have prod : r*z.1 = w := div_mul_cancel₀ _ nz
  let L := levi (shift (i := 0) (j := 2) (by decide) r)
  let g := weyl P
  have compare (v : P × P) (hv : c*(r*v.1) ∈ D.O) (y : P) :
      (M.ω (a g) (M.ω L f)).val (y,v) = (M.ω (a g) f).val (y,v) := by
    have eq := swap
    rw [weyl_eq ha] at eq
    unfold g L
    rw [weyl_eq ha,← LinearEquiv.mul_apply,← map_mul,exchange_shift,map_mul,
      LinearEquiv.mul_apply,eq,M.mixed_phase]
    by_cases h : f.val (y,v) = 0
    · rw [h,mul_zero]
    rw [triv _ (D.O.mul_mem (D.O.mul_mem (by simp) hv) (supp y v h)),Units.val_one,one_mul]
  have h := (M.on_line D nc ha).compare g⁻¹ (M.ω (a g) (M.ω L f)) (M.ω (a g) f)
    z (compare z (by rw [prod]; exact hw))
    (compare (-z) (by simpa [prod] using D.O.neg_mem hw)) t
  change (M.ω (a g⁻¹) (M.ω (a g) (M.ω L f))).val (t,z) =
    (M.ω (a g⁻¹) (M.ω (a g) f)).val (t,z) at h
  have cancel (v : Three k P) : M.ω (a g⁻¹) (M.ω (a g) v) = v := by
    rw [← LinearEquiv.mul_apply,← map_mul,← map_mul,inv_mul_cancel,map_one,map_one]
    rfl
  rw [cancel,cancel] at h
  unfold L at h
  rwa [M.shift_value,prod] at h

include nc ha in
theorem axis_period (triv : ∀ u ∈ D.O, ψ u = 1)
    (supp : ∀ y z, f.val (y,z) ≠ 0 → y ∈ D.O)
    (swap : M.ω (a (weyl P)) f = f) {w : P} (hw : c*w ∈ D.O)
    (t : P) (z : P × P) : f.val (t+w,z) = f.val (t,z) := by
  by_cases zero : z.1 = 0
  · have near (x : P) : ∀ᶠ n : ℕ in atTop, f.val (x,D.t^n,z.2) = f.val (x,z) := by
      have l : Tendsto (fun n : ℕ => (x,D.t^n,z.2)) atTop (𝓝 (x,z)) := by
        simpa only [← zero,Prod.mk.eta] using!
          (tendsto_const_nhds (x := x)).prodMk_nhds
            (D.lim.prodMk_nhds (tendsto_const_nhds (x := z.2)))
      exact l.eventually ((IsLocallyConstant.iff_eventually_eq _).mp f.property.1 (x,z))
    obtain ⟨n,h,h'⟩ := ((near (t+w)).and (near t)).exists
    rw [← h,← h']
    exact M.period_at D nc ha triv supp swap hw t _ (pow_ne_zero n D.nz)
  exact M.period_at D nc ha triv supp swap hw t z zero

end
end ACSP.Sp.ThreeVariables
