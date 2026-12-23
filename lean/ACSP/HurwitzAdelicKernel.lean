import ACSP.HurwitzAdelicProjection

/-! # The kernel in the compact open and the kernel in the full group

Both have the induced topology. Restricting the domain from the full
completion to the inverse image of U leaves the kernel unchanged.
-/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
open Sp FiniteModel FiniteModel.Blocks Inflation
variable {G : Type} [Group G]

open Sp.Parameter LevelSpace Levels Kernel CentralRestriction ACSP.Hurwitz.Integral Topology Filter
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
variable {p : ℕ} [Fact p.Prime] {N : Subgroup H}
    {R : Reduction N G} {C : CentralQuotient (ZMod p) G}
    {B : Type}
    [Group B] [TopologicalSpace B] [T2Space B] {L : LinearLift R C}


open ACSP.Arithmetic Detection
variable {S Y : Type} [Group S] [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    [T2Space Y] [TotallyDisconnectedSpace Y] {ρ : S →* Y} {U : OpenSubgroup Y}
local notation "Λ" => ACSP.Arithmetic.lattice ρ U
local notation "pr₀" => ACSP.Arithmetic.p ρ U

namespace AdelicLevel
variable (M : AdelicLevel L ρ U B)
local notation "E₀" => ACSP.Arithmetic.level ρ U
local notation "K₀" => MonoidHom.ker (ACSP.Arithmetic.p ρ U)
local notation "T₀" => GroupOf ρ U
variable {k : Type} [Field k]

omit [T2Space B] in
theorem kernel_iff (x : E₀) : x ∈ M.projection.π.ker ↔ pr₀ x.val = 1 := by
  rw [MonoidHom.mem_ker]
  change M.pair (toOpen ρ U x) = 1 ↔ _
  rw [← M.pair.map_one]
  exact ⟨fun h => congrArg Subtype.val (M.pair.injective h),
    fun h => congrArg M.pair (Subtype.ext h)⟩

def kernelMap : K₀ →* M.projection.π.ker where
  toFun x := ⟨Subgroup.inclusion (ker_le pr₀ U) x,
    (M.kernel_iff _).mpr (MonoidHom.mem_ker.mp x.property)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

omit [T2Space B] in
theorem kernel_surjective : Function.Surjective M.kernelMap := by
  intro x
  exact ⟨⟨x.val.val,MonoidHom.mem_ker.mpr ((M.kernel_iff _).mp x.property)⟩,rfl⟩

def transfer : Kernel.V M.projection.π.ker k →ₗ[k] Kernel.V K₀ k where
  toFun f := ⟨f.val ∘ M.kernelMap,fun x y => by simp only [Function.comp_apply,map_mul,f.property.1],
    f.property.2.comp_continuous ((continuous_subtype_val.subtype_mk _).subtype_mk _)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [T2Space B] in
theorem transfer_injective : Function.Injective (M.transfer (k := k)) := by
  intro f g h
  apply Subtype.ext
  funext x
  obtain ⟨y,rfl⟩ := M.kernel_surjective x
  exact congrFun (congrArg Subtype.val h) y

omit [T2Space B] in
theorem transfer_action (x : E₀) (f : Kernel.V M.projection.π.ker k) :
    M.transfer (onV E₀ M.projection.π.ker k x f) =
      onV T₀ K₀ k x.val (M.transfer f) := rfl

end AdelicLevel

end
end ACSP.Hurwitz.Arithmetic
