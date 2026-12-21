import ACSP.RealCornerSymmetry

/-! # A continuous lift of minus the orthogonal reflection in a nonzero vector -/
namespace ACSP.Cayley.Double.Corner
open Matrix Entries Module
open scoped Matrix Matrix.Norms.Elementwise LocalAlbert
noncomputable section
attribute [local instance] LocalAlbert.group
variable {O : Type} [NormedEntries O] [NormedSpace ℝ O] [StarRing O]
    [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] [FiniteDimensional ℝ O] [Nontrivial O]
    {d : ℝˣ} {S : ScalarStar ℝ O} (M : Composition ℝ O)
    (dim : finrank ℝ O = 8) (pos : ∀ x : O, x ≠ 0 → 0 < M.norm x)
local notation "J" => space (weights d) S
local notation "G" => automorphisms (weights d) S
local notation "e" => (fun i : Fin 3 => (axisIn i 1 : J))
local notation "Q" => form M
local notation "R" => Orthogonal.reflect (form M)
local notation "t₀" => ((1,0) : ℝ × O)


def normalizeCorner (x : ℝ × O) : ℝ × O := (Real.sqrt (Q x x))⁻¹ • x

include pos in
omit [FiniteDimensional ℝ O] in
theorem normalize_length {x : ℝ × O} (hx : x ≠ 0) :
    Q (normalizeCorner M x) (normalizeCorner M x) = 1 := by
  have h := form_positive M pos x hx
  rw [normalizeCorner,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← pow_two,inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']

include pos in
omit [FiniteDimensional ℝ O] in
theorem normalize_reflect {x : ℝ × O} (hx : x ≠ 0) (y : ℝ × O) :
    R (normalizeCorner M x) y = R x y := by
  have h := form_positive M pos x hx
  rw [Orthogonal.reflect_apply,Orthogonal.reflect_apply,normalize_length M pos hx,
    normalizeCorner,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_smul]
  congr 2
  rw [show 2 / Q x x = 2 * ((Real.sqrt (Q x x))⁻¹)^2 by
    rw [inv_pow,Real.sq_sqrt h.le,div_eq_mul_inv]]
  ring

omit [Nontrivial O] in
theorem continuous_corner_sign (p : J) :
    Continuous (fun v => signAction (cornerPoint d S v) p) := by
  have c : Continuous (cornerPoint d S) :=
    (continuous_const (y := (2:ℝ)⁻¹)).smul ((continuous_const (y := e 0 + e 1)).add (block d S).continuous_of_finiteDimensional)
  have k := (jordanProduct d S).mul.continuous.comp c
  have step {f : (ℝ × O) → J} (cf : Continuous f) :
      Continuous (fun v => twiceLeft (cornerPoint d S v) (f v) - f v) := by
    have eq (v : ℝ × O) : twiceLeft (cornerPoint d S v) (f v) =
        (2:ℝ) • (jordanProduct d S).mul (cornerPoint d S v) (f v) := by
      rw [jordanProduct_apply]; rfl
    simp_rw [eq]
    exact ((continuous_const (y := (2:ℝ))).smul (k.clm_apply cf)).sub cf
  have t := step (step (continuous_const (y := p)))
  exact (t.add t).sub continuous_const

theorem continuous_corner_form :
    Continuous (fun x : ℝ × O => Q x x) := by
  exact ((LinearMap.toContinuousLinearMap.toLinearMap.comp Q).toContinuousLinearMap.continuous.clm_apply
    continuous_id)

variable (d S)
open scoped Classical
def normalSign (dim : finrank ℝ O = 8) (pos : ∀ x : O, x ≠ 0 → 0 < M.norm x) (x : ℝ × O) : G :=
  if h : x ≠ 0 then
    (corner_symmetry (d := d) (S := S) M dim pos _ (normalize_length M pos h)).choose
  else 1

set_option maxHeartbeats 600000 in
include dim pos in
theorem normalSign_spec {x : ℝ × O} (hx : x ≠ 0) :
    let s := normalSign d S M dim pos x
    (∀ p, s.val p = signAction (cornerPoint d S (normalizeCorner M x)) p) ∧
      s.val (e 2) = e 2 ∧ s * s = 1 ∧
      ∀ y, s.val (block d S y) = block d S (-(R x y)) := by
  dsimp only
  rw [normalSign,dite_eq_left hx]
  obtain ⟨a,b,c,f⟩ := (corner_symmetry (d := d) (S := S) M dim pos _
    (normalize_length M pos hx)).choose_spec
  exact ⟨a,b,c,fun y => by rw [f,normalize_reflect M pos hx]⟩

include dim pos in
theorem normalSign_ct {x : ℝ × O} (hx : x ≠ 0) :
    ContinuousAt (normalSign d S M dim pos) x := by
  have n : ContinuousAt (normalizeCorner M) x :=
    ((continuous_corner_form M).sqrt.continuousAt.inv₀
      (Real.sqrt_pos.mpr (form_positive M pos x hx)).ne').smul continuousAt_id
  apply LocalAlbert.induced.continuousAt_iff.mpr
  apply continuousAt_pi.mpr
  intro p
  apply (continuous_subtype_val.continuousAt.comp
    ((continuous_corner_sign p).continuousAt.comp n)).congr
  filter_upwards [(isOpen_ne_fun continuous_id (continuous_const (y := (0 : ℝ × O)))).mem_nhds hx] with y hy
  exact (congrArg Subtype.val ((normalSign_spec d S M dim pos hy).1 p)).symm

end
end ACSP.Cayley.Double.Corner
