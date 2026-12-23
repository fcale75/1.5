import ACSP.SchwartzIntegralBall

/-! # Uniform bounds from a single primitive test function -/
namespace ACSP.Sp.Parameter
open Matrix Weil Weil.LatticeTest IsLocalRing
noncomputable section
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
set_option maxHeartbeats 1800000
variable {E : Type} [NormedField E] [IsUltrametricDist E]
local notation "O" => Hecke.integers E
open Schwartz
variable {χ : Multiplicative P →* (Hecke.integers E)ˣ}
    (lc : IsLocallyConstant (fun t : P => χ (.ofAdd t)))
local notation "ι" => residueMap (O) E (I → P)
local notation "ψ" => reduce_lc (algebraMap (O) E) lc

omit [DecidableEq I] in
theorem S_bound (v : Vec I P) (t : P) (f : Test E I P) :
    maximum (S (ψ) v t f) ≤ maximum f := by
  apply (maximum_le _ _).mpr
  intro x
  obtain ⟨u,y,rfl⟩ := Sp.split v
  rw [apply_pair,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (show ‖(χ (.ofAdd (t + u ⬝ᵥ (x - (2:P)⁻¹ • y)))).val.val‖ ≤ 1 from
      (χ _).val.property)).trans (le_maximum f _)

omit [DecidableEq I] in
def boundedPreimage (T : Test E I P ≃ₗ[E] Test E I P) {r : ℝ} (hr : 0 ≤ r) :
    Submodule (O) (LatticeTest (O) (I → P)) where
  carrier := { f | maximum (T (ι f)) ≤ r }
  zero_mem' := by
    change maximum (T (ι 0)) ≤ r
    rw [map_zero,map_zero]
    exact (maximum_le _ _).mpr (fun _ => (norm_zero : ‖(0:E)‖ = 0).trans_le hr)
  add_mem' := by
    intro f g hf hg
    change maximum (T (ι f)) ≤ r at hf
    change maximum (T (ι g)) ≤ r at hg
    change maximum (T (ι (f+g))) ≤ r
    rw [map_add,map_add]
    apply (maximum_le _ _).mpr
    intro x
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((le_maximum _ x).trans hf) ((le_maximum _ x).trans hg))
  smul_mem' := by
    intro c f hf
    change maximum (T (ι f)) ≤ r at hf
    change maximum (T (ι (c • f))) ≤ r
    rw [map_smul,← IsScalarTower.algebraMap_smul E c (ι f),map_smul]
    exact (maximum_le _ _).mpr (fun x =>
      (norm_mul c.val ((T (ι f)).val x)).trans_le
        ((mul_le_of_le_one_left (norm_nonneg _) c.property).trans ((le_maximum _ x).trans hf)))

theorem primitive_bound (nt : ∃ t, reduce (residue (O)) χ (.ofAdd t) ≠ 1)
    (T : Test E I P ≃ₗ[E] Test E I P) (g : GroupSp I P)
    (cov : ∀ v f, T (S (ψ) v 0 f) = S (ψ) (act g v) 0 (T f))
    (b : LatticeTest (O) (I → P)) (x : I → P) (unit : IsUnit (b.val x))
    (f : LatticeTest (O) (I → P)) : maximum (T (ι f)) ≤ maximum (T (ι b)) := by
  let V := boundedPreimage T (show 0 ≤ maximum (T (ι b)) from norm_nonneg _)
  suffices h : V = ⊤ from (show f ∈ V by rw [h]; trivial)
  refine integral_cyclic lc nt _ ?_ b (show maximum (T (ι b)) ≤ maximum (T (ι b)) from le_rfl) x unit
  intro v a ha
  change maximum (T (ι (integralS lc v 0 a))) ≤ _
  rw [reduce_integralS,cov]
  exact (S_bound lc _ _ _).trans ha

end
end ACSP.Sp.Parameter
