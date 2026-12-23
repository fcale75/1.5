import ACSP.DepthAutomorphism

/-! # Pulling characters back along the inverse automorphism -/
namespace ACSP.Sp.Parameter.Depth
open Matrix Weil
open scoped Matrix
noncomputable section
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {c s : Pˣ} {t : P}
open Kernel Levels Topology Filter
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous Sp.symplectic_topology
variable {E k : Type} [Field k] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {q : E →* GroupSp I P} (onto : Function.Surjective q)
    (int : Integral O) (mem : t ∈ O) (nz : t ≠ 0)
local notation "Bₜ" => subgroup I int mem nz
local notation "μ" => adelicV k onto (ker_inner q)
variable (e : E ≃ₜ* E) (M : Vec I P ≃ₗ[P] Vec I P)
    (compatible : ∀ g x, M (act (q g) x) = act (q (e g)) (M x))

omit [IsTopologicalGroup E] in
theorem same_matrix {g h : GroupSp I P} (eq : ∀ x, act g x = act h x) : g = h := by
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  exact eq _

include compatible in
omit [IsTopologicalGroup E] in
theorem preserves_kernel (g : E) : q (e g) = 1 ↔ q g = 1 := by
  constructor
  · intro h
    apply same_matrix
    intro x
    apply M.injective
    rw [compatible,h,act_one,act_one]
  intro h
  apply same_matrix
  intro x
  obtain ⟨y,rfl⟩ := M.surjective x
  rw [← compatible,h,act_one,act_one]

def kernel_auto (pres : ∀ g, q (e g) = 1 ↔ q g = 1) : q.ker ≃ₜ* q.ker where
  toFun x := ⟨e x.val,(pres _).mpr x.property⟩
  invFun x := ⟨e.symm x.val,(pres _).mp (by rw [e.apply_symm_apply]; exact x.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv x := Subtype.ext (e.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul e _ _)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

include compatible in
theorem character_action (k : Type) [Field k] :
    ∃ T : V q.ker k ≃ₗ[k] V q.ker k,
      ∀ g h : GroupSp I P, (∀ x, M (act g x) = act h (M x)) →
        ∀ y, T (adelicV k onto (ker_inner q) g y) = adelicV k onto (ker_inner q) h (T y) := by
  let l := kernel_auto e (preserves_kernel e M compatible)
  refine ⟨Arithmetic.pull k l.symm,fun g h eq y => ?_⟩
  obtain ⟨a,rfl⟩ := onto g
  have ident : h = q (e a) := by
    apply same_matrix
    intro x
    obtain ⟨z,rfl⟩ := M.surjective x
    rw [← eq,compatible]
  rw [ident,adelicV_apply,adelicV_apply]
  apply Subtype.ext
  funext x
  change y.val (a⁻¹ • l.symm x) = y.val (l.symm ((e a)⁻¹ • x))
  apply congrArg y.val
  apply Subtype.ext
  change a⁻¹ * e.symm x.val * (a⁻¹)⁻¹ = e.symm ((e a)⁻¹ * x.val * ((e a)⁻¹)⁻¹)
  rw [map_mul,map_mul,map_inv,map_inv,map_inv,e.symm_apply_apply]

end
end ACSP.Sp.Parameter.Depth
