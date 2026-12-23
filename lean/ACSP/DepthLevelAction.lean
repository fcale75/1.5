import ACSP.DepthLevelStabilizer

/-! # Action of the rational normalizer on the kernel characters -/
namespace ACSP.Sp.Parameter.Depth
open Kernel Levels Arithmetic
noncomputable section
variable {S G k : Type} [Group S] [Group G] [Field k] [TopologicalSpace G]
    [IsTopologicalGroup G]
    {δ : S →* G} {U : OpenSubgroup G} {W : Subgroup G}
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {t : P}
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous Sp.symplectic_topology
namespace Tower
variable (D : Tower δ U I O)
local notation "Π" => Arithmetic.p δ U
local notation "E₀" => GroupOf δ U
variable {π : Pˣ} (mem : π.val ∈ O) (n : ℕ)
local notation "L" => subgroup I D.int (O.pow_mem mem n) (pow_ne_zero n π.ne_zero)
local notation "A₀" => D.atSubgroup (OpenSubgroup.toSubgroup (L))
local notation "H₀" => Subgroup.comap (Π) (A₀)
local notation "Γ₀" => D.gamma mem n
variable (s : S) (pres : ∀ x : D.gamma mem n, s⁻¹ * x.val * s ∈ D.gamma mem n)
local notation "s₀" => j δ U s
local notation "z₀" => D.place.proj (δ s)

def back (x : D.ambient) : D.ambient :=
  ⟨(s₀)⁻¹ * x.val * (s₀),by
    change (Π) _ ∈ D.B
    rw [map_mul,map_mul,map_inv]
    exact D.stabilizes_away mem n s pres _ x.property⟩

theorem back_proj (x : D.ambient) :
    D.localMap (D.back mem n s pres x) = (z₀)⁻¹ * D.localMap x * (z₀) := by
  change D.place.proj ((Π) ((s₀)⁻¹ * x.val * (s₀))) = _
  simp only [map_mul,map_inv]
  rfl

def backKernel (x : D.localMap.ker) : D.localMap.ker :=
  ⟨D.back mem n s pres x.val,MonoidHom.mem_ker.mpr (by
    rw [D.back_proj,MonoidHom.mem_ker.mp x.property,mul_one,inv_mul_cancel])⟩

def turn (k : Type) [Field k] : D.space k →ₗ[k] D.space k where
  toFun f := ⟨f.val ∘ D.backKernel mem n s pres,by
    intro x y
    have e : D.backKernel mem n s pres (x*y) =
        D.backKernel mem n s pres x * D.backKernel mem n s pres y := by
      apply Subtype.ext
      apply Subtype.ext
      change (s₀)⁻¹ * (x.val.val*y.val.val) * (s₀) =
        ((s₀)⁻¹*x.val.val*(s₀))*((s₀)⁻¹*y.val.val*(s₀))
      group
    simp only [Function.comp_apply,e,f.property.1],
    f.property.2.comp_continuous
      ((continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul
        continuous_const |>.subtype_mk _ |>.subtype_mk _)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [T2Space G]
local notation "T₀" => D.turn mem n s pres k
local notation "ρ₀" => D.representation k

theorem turn_local (inside : δ s ∈ D.B) (f : D.space k) :
    (T₀) f = (ρ₀) (z₀) f := by
  let x : D.ambient := ⟨s₀,inside⟩
  change _ = adelicV k D.onto (ker_inner D.localMap) (D.localMap x) f
  rw [adelicV_apply]
  apply Subtype.ext
  funext y
  change f.val _ = f.val (x⁻¹ • y)
  apply congrArg f.val
  apply Subtype.ext
  apply Subtype.ext
  change (s₀)⁻¹*y.val.val*(s₀) = (s₀)⁻¹*y.val.val*(s₀)⁻¹⁻¹
  rw [inv_inv]

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1500000 in
theorem turn_twist (g : GroupSp I P) (f : D.space k) :
    (ρ₀) g ((T₀) f) = (T₀) ((ρ₀) ((z₀)⁻¹ * g * (z₀)) f) := by
  obtain ⟨x,rfl⟩ := D.onto g
  rw [← D.back_proj mem n s pres x]
  have := Kernel.conjugation_continuous D.localMap.ker
  unfold representation
  rw [adelicV_apply k D.onto (ker_inner D.localMap) x,
    adelicV_apply k D.onto (ker_inner D.localMap) (D.back mem n s pres x)]
  apply Subtype.ext
  funext y
  change f.val (D.backKernel mem n s pres (x⁻¹ • y)) =
    f.val ((D.back mem n s pres x)⁻¹ • D.backKernel mem n s pres y)
  apply congrArg f.val
  apply Subtype.ext
  apply Subtype.ext
  change (s₀)⁻¹ * (x.val⁻¹*y.val.val*x.val⁻¹⁻¹) * (s₀) =
    ((s₀)⁻¹*x.val*(s₀))⁻¹ * ((s₀)⁻¹*y.val.val*(s₀)) * ((s₀)⁻¹*x.val*(s₀))⁻¹⁻¹
  group

end Tower
end
end ACSP.Sp.Parameter.Depth
