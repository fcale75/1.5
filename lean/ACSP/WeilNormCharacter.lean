import ACSP.SchrodingerNormBound

/-! # The norm multiplier is a character of the symplectic group -/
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

theorem norm_multiplier (nt : ∃ t, reduce (residue (O)) χ (.ofAdd t) ≠ 1)
    (T : Test E I P ≃ₗ[E] Test E I P) (g : GroupSp I P)
    (cov : ∀ v f, T (S (ψ) v 0 f) = S (ψ) (act g v) 0 (T f))
    (φ : Test E I P) (nz : φ ≠ 0) :
    ∃ r : ℝ, ∀ f, maximum (T f) = r * maximum f := by
  obtain ⟨_,b,_,_,unit⟩ := primitive_of_peak φ nz
  refine ⟨maximum (T (ι b)),?_⟩
  intro f
  by_cases z : f = 0
  · rw [z,map_zero,show maximum (0 : Test E I P) = 0 from norm_zero,mul_zero]
  obtain ⟨a,c,val,eq,hc⟩ := primitive_of_peak f z
  have same := le_antisymm (primitive_bound lc nt T g cov b _ unit c)
    (primitive_bound lc nt T g cov c _ hc b)
  conv_lhs => rw [eq,map_smul,maximum_smul,same,val,mul_comm]

theorem perfect_multiplier {G H V : Type} [Group G] [Group H] [Group.IsPerfect H]
    (p : G →* H) (onto : Function.Surjective p) (w : V → ℝ)
    (v : V) (nz : w v ≠ 0) (a : G → V → V)
    (one : ∀ f, a 1 f = f) (mul : ∀ g h f, a (g*h) f = a g (a h f))
    (scale : ∀ g, ∃ r : ℝ, ∀ f, w (a g f) = r * w f)
    (sign : ∀ g, p g = 1 → w (a g v) = w v) :
    ∀ g f, w (a g f) = w f := by
  choose r hr using scale
  let μ : G →* ℝ := {
    toFun := r
    map_one' := by
      apply mul_right_cancel₀ nz
      rw [← hr,one,one_mul]
    map_mul' g h := by
      apply mul_right_cancel₀ nz
      rw [← hr,mul,hr,hr,mul_assoc] }
  have ker : p.ker ≤ μ.toHomUnits.ker := by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    change r g = (1:ℝ)
    apply mul_right_cancel₀ nz
    rw [← hr,sign g (MonoidHom.mem_ker.mp hg),one_mul]
  let ν := p.liftOfRightInverseAux _ (Function.rightInverse_surjInv onto) μ.toHomUnits ker
  intro g f
  have e : ν (p g) = 1 :=
    Abelianization.commutator_subset_ker ν Group.IsPerfect.mem_commutator
  unfold ν at e
  rw [MonoidHom.liftOfRightInverseAux_comp_apply] at e
  rw [hr,show r g = 1 from congrArg Units.val e,one_mul]

end
end ACSP.Sp.Parameter
