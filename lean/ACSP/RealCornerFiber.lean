import ACSP.RealCornerMove

/-! # The fiber of evaluation fixes one additional vector -/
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


variable (d S)
local notation "s₀" => normalSign d S M dim pos
local notation "move₀" => cornerMove d S M dim pos W
local notation "π₀" => cornerOrbit (d := d) (S := S) M W
variable (x : cornerSphere M W)

omit [FiniteDimensional ℝ O] [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] in
theorem block_injective : Function.Injective (block d S) := by
  intro a b h
  have h₁ := congrArg (fun p : J => p.val 0 0) h
  have h₂ := congrArg (fun p : J => p.val 0 1) h
  rw [block_val,block_val] at h₁ h₂
  exact Prod.ext (smul_left_injective ℝ (one_ne_zero : (1:O) ≠ 0) h₁) h₂

include dim pos in
theorem cornerMove_lift (y z : X) (h : cornerSum M W (y,z) ≠ 0)
    (g : E) (hg : π₀ x g = y) : π₀ x (move₀ (y,z) g) = z := by
  apply Subtype.ext
  apply Subtype.ext
  apply block_injective d S
  rw [cornerOrbit_eq,cornerMove,dite_eq_left h]
  change (s₀ (cornerSum M W (y,z))).val
    ((s₀ (cornerSum M W (y,y))).val (g.val.val (block d S x.val.val))) = _
  have ny := cornerSum_diag M W y
  rw [← cornerOrbit_eq M W x g,hg,(normalSign_spec d S M dim pos ny).2.2.2,
    cornerSum_carry M pos W y y ny,neg_neg,(normalSign_spec d S M dim pos h).2.2.2,
    cornerSum_carry M pos W y z h,neg_neg]

include dim pos in
def cornerMotion : FrameLift.Motion (π₀ x) where
  U := {p | cornerSum M W p ≠ 0}
  op := isOpen_ne_fun (cornerSum_ct M W) continuous_const
  diag := cornerSum_diag M W
  move := move₀
  fixed := cornerMove_fixed d S M dim pos W
  lift := cornerMove_lift d S M dim pos W x
  ct := fun z hz => (cornerMove_ct d S M dim pos W hz.1 z.2).continuousWithinAt

def frameOrigin : E := ⟨1,rfl,fun _ _ => rfl⟩

local notation "o₀" => frameOrigin d S W
theorem frameFiber_iff (g : E) : π₀ x g = π₀ x o₀ ↔
    g.val.val (block d S x.val.val) = block d S x.val.val := by
  constructor
  · intro h
    rw [← cornerOrbit_eq M W x g,h,cornerOrbit_eq]
    rfl
  intro h
  apply Subtype.ext
  apply Subtype.ext
  apply block_injective d S
  rw [cornerOrbit_eq,cornerOrbit_eq,h]
  rfl

def frameFiber : {g : E // π₀ x g = π₀ x o₀} ≃ₜ frameFix d S (W ⊔ Submodule.span ℝ {x.val.val}) where
  toFun g := ⟨g.val.val,g.val.property.1,by
    intro y hy
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hb
    rw [map_add,map_smul,map_add,map_smul,g.val.property.2 a ha,
      (frameFiber_iff d S M W x g.val).mp g.property]⟩
  invFun g := ⟨⟨g.val,g.property.1,fun w hw => g.property.2 w (Submodule.mem_sup_left hw)⟩,
    (frameFiber_iff d S M W x _).mpr (g.property.2 _ (Submodule.mem_sup_right
      (Submodule.subset_span (Set.mem_singleton _))))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by apply Continuous.subtype_mk; exact continuous_subtype_val.comp continuous_subtype_val
  continuous_invFun := by apply Continuous.subtype_mk; apply Continuous.subtype_mk; exact continuous_subtype_val

include dim pos in
theorem frame_step (base : SimplyConnectedSpace X)
    (fiber : SimplyConnectedSpace (frameFix d S (W ⊔ Submodule.span ℝ {x.val.val}))) : SimplyConnectedSpace E := by
  apply (cornerMotion d S M dim pos W x).simply (cornerOrbit_ct d S M W x) o₀
  exact (frameFiber d S M W x).toHomotopyEquiv.simplyConnectedSpace

end
end ACSP.Cayley.Double.Corner
