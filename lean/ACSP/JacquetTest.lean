import ACSP.WildTraceCenter
import ACSP.PrincipalHecke

/-! # Testing central operators on the Jacquet module of permutation representations

For each arbitrarily small principal subgroup J test just the vector
[J] of k[G/J] modulo the upper unipotent differences. Any fixed vector
in any smooth representation is the image of such a vector. -/
namespace ACSP.Picard.Sim.Ball
open CosetInduction Filter
noncomputable section
variable {t : ℕ} [Fact t.Prime] {I k Z : Type} [Fintype I] [Field k] [CommRing Z]
    (C : SmoothCenter (GroupAt ℚ_[t] I) k Z)
local notation "G" => GroupAt ℚ_[t] I
local notation "U" => upper ℚ_[t] I
local notation "K" => fullLevel t I
local notation "π" n => perm (K n) k
local notation "δ" => origin t I k

def JacquetTest (z : Z) (g : Fin 3 → G) : Prop :=
  ∃ᶠ n in atTop, coefficients (K n) C (full_open n) z - (∑ j, (π n) (g j) (δ n)) ∈
    differences (π n) (U)

variable {C}
variable {V : Type} [AddCommGroup V] [Module k V] {ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V}
    {z : Z} {g : Fin 3 → GroupAt ℚ_[t] I}

set_option maxHeartbeats 850000

theorem JacquetTest.functional (test : JacquetTest C z g) (sm : Smooth ρ)
    (l : V →ₗ[k] k) (invariant : ∀ u ∈ U, ∀ v, l (ρ u v) = l v) (v : V) :
    l (C.act ρ sm z v) = ∑ j, l (ρ (g j) v) := by
  obtain ⟨q,hq⟩ := has_level ρ sm v
  obtain ⟨n,diff,le⟩ := (test.and_eventually (eventually_ge_atTop q)).exists
  have fix : ∀ a ∈ K n, ρ a v = v := fun a ha => hq a (full_anti le ha)
  let F := evaluate ρ fix
  have vanish : differences (π n) (U) ≤ LinearMap.ker (l.comp F) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u,x⟩,rfl⟩
    apply LinearMap.mem_ker.mpr
    simp only [MonoidHom.comp_apply,Subgroup.subtype_apply,MonoidHom.one_apply,Units.val_one,one_smul]
    change l (F ((π n) u.val x - x)) = 0
    rw [map_sub,map_sub,show F ((π n) u.val x) = ρ u.val (F x) from
      evaluate_equivariant ρ fix u.val x,invariant _ u.property,sub_self]
  have h := LinearMap.mem_ker.mp (vanish diff)
  rw [map_sub,sub_eq_zero,map_sum] at h
  rw [fixed_action (K n) (full_open n) C ρ sm z fix]
  refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
  change l (evaluate ρ fix ((π n) (g j) (δ n))) = _
  rw [evaluate_equivariant,origin_eval]

theorem JacquetTest.induced (test : JacquetTest C z g) (sm : Smooth ρ)
    {χ : Torus ℚ_[t] I →* kˣ} (e : Principal.Embeds (U) diag χ ρ)
    {a : Fin 3 → Torus ℚ_[t] I} (ha : ∀ j, g j = diag (a j))
    (v : V) : C.act ρ sm z v = (∑ j, (χ (a j)).val) • v := by
  obtain ⟨f,inj,hf⟩ := e
  let l := (LinearMap.proj (1 : G)).comp ((Principal.space (U) diag χ).subtype.comp f)
  have eq (u : G) (hu : u ∈ U) (d : Torus ℚ_[t] I) (x : V) :
      l (ρ (u * diag d) x) = (χ d).val * l x := by
    change (f (ρ _ x)).val 1 = (χ d).val * (f x).val 1
    rw [hf]
    change (f x).val (1 * (u * diag d)) = _
    simpa only [mul_one,one_mul] using (f x).property.2 u hu d 1
  have invar (u : G) (hu : u ∈ U) (x : V) : l (ρ u x) = l x := by
    simpa using eq u hu 1 x
  have scalar (x : V) : l (C.act ρ sm z x) = (∑ j, (χ (a j)).val) * l x := by
    rw [test.functional sm l invar,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [ha]
    simpa only [one_mul] using eq 1 (U).one_mem (a j) x
  apply inj
  apply Subtype.ext
  funext h
  have at_h (x : V) : l (ρ h x) = (f x).val h := by
    change (f (ρ h x)).val 1 = _
    rw [hf]
    change (f x).val (1*h) = _
    rw [one_mul]
  rw [← at_h,← at_h,C.commutes,map_smul,scalar,map_smul,smul_eq_mul]

end
end ACSP.Picard.Sim.Ball
