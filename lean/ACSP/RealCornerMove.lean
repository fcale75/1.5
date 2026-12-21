import ACSP.RealCornerNormal
import ACSP.RealCornerOrbit
import ACSP.FrameFiber

/-! # Moving a unit corner vector while fixing the prescribed subspace -/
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
local notation "V" => (ℝ × O)
variable (W : Submodule ℝ (ℝ × O))
local notation "N" => LinearMap.BilinForm.orthogonal (form M) W
local notation "X" => cornerSphere M W
local notation "E" => frameFix d S W


local notation "R" => Orthogonal.reflect (form M)
local notation "s₀" => normalSign d S M dim pos
open scoped Classical
open Topology Filter

def cornerSum (p : X × X) : V := p.1.val.val + p.2.val.val

omit [FiniteDimensional ℝ O] in
theorem cornerSum_ct : Continuous (cornerSum M W) := by
  unfold cornerSum
  fun_prop

omit [FiniteDimensional ℝ O] in
theorem cornerSum_diag (x : X) : cornerSum M W (x,x) ≠ 0 := by
  intro h
  change x.val.val + x.val.val = 0 at h
  rw [← two_smul ℝ,smul_eq_zero] at h
  have eq := x.property
  rw [h.resolve_left two_ne_zero,map_zero] at eq
  exact zero_ne_one eq

include pos in
omit [FiniteDimensional ℝ O] in
theorem cornerSum_carry (x y : X) (h : cornerSum M W (x,y) ≠ 0) :
    R (cornerSum M W (x,y)) x.val.val = -y.val.val := by
  have eq : cornerSum M W (x,y) = x.val.val - -y.val.val := by simp [cornerSum]
  rw [eq] at h ⊢
  apply Orthogonal.carry_difference _ (form_symm M) _ (form_positive M pos _ h).ne'
  rw [map_neg,map_neg,LinearMap.neg_apply,neg_neg,x.property,y.property]

variable (d S)
def cornerMove
    (p : X × X) (g : E) : E :=
  if h : cornerSum M W p ≠ 0 then
    ⟨normalSign d S M dim pos (cornerSum M W p) *
      normalSign d S M dim pos (cornerSum M W (p.1,p.1)) * g.val,by
      obtain ⟨_,a,_,u⟩ := normalSign_spec d S M dim pos h
      obtain ⟨_,b,_,v⟩ := normalSign_spec d S M dim pos (cornerSum_diag M W p.1)
      constructor
      · change (normalSign d S M dim pos _).val
          ((normalSign d S M dim pos _).val (g.val.val (e 2))) = _
        rw [g.property.1,b,a]
      intro w hw
      have perp (q : X × X) : R (cornerSum M W q) w = w := by
        rw [Orthogonal.reflect_apply,form_symm M _ w,cornerSum,map_add (Q w),
          q.1.val.property w hw,q.2.val.property w hw,add_zero,mul_zero,zero_smul,sub_zero]
      change (normalSign d S M dim pos _).val
        ((normalSign d S M dim pos _).val (g.val.val (block d S w))) = _
      rw [g.property.2 w hw,v,perp,u,map_neg (R _),perp,neg_neg]⟩
  else g

include dim pos in
theorem cornerMove_fixed (x : X) (g : E) : cornerMove d S M dim pos W (x,x) g = g := by
  rw [cornerMove,dite_eq_left (cornerSum_diag M W x)]
  apply Subtype.ext
  dsimp only
  rw [(normalSign_spec d S M dim pos (cornerSum_diag M W x)).2.2.1,one_mul]

include dim pos in
theorem cornerMove_ct {p : X × X} (h : cornerSum M W p ≠ 0) (g : E) :
    ContinuousAt (fun z : (X × X) × E => cornerMove d S M dim pos W z.1 z.2) (p,g) := by
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  have c := (cornerSum_ct M W).comp (continuous_fst (Y := E))
  have b : Continuous (fun z : (X × X) × E => cornerSum M W (z.1.1,z.1.1)) :=
    (cornerSum_ct M W).comp (by fun_prop)
  have u := (normalSign_ct d S M dim pos h).comp (f := cornerSum M W ∘ Prod.fst) (c.continuousAt (x := (p,g)))
  have v := (normalSign_ct d S M dim pos (cornerSum_diag M W p.1)).comp
    (f := fun z : (X × X) × E => cornerSum M W (z.1.1,z.1.1)) (b.continuousAt (x := (p,g)))
  apply ((u.mul v).mul (continuous_subtype_val.comp continuous_snd).continuousAt).congr
  filter_upwards [(isOpen_ne_fun c (continuous_const (y := (0 : V)))).mem_nhds h] with z hz
  change cornerSum M W z.1 ≠ 0 at hz
  simp only [Pi.mul_apply,Function.comp_apply,cornerMove,dite_eq_left hz]

end
end ACSP.Cayley.Double.Corner
