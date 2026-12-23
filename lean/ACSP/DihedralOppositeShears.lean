import ACSP.DihedralShearFamily

/-! # The image contains all transvections on two nonorthogonal lines -/
namespace ACSP.Sp.RankOne
open Matrix Module
open scoped Matrix
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

theorem opposite_ne (i : I) : x i (1:K) * y i 1 ≠ y i 1 * x i 1 := by
  intro e
  let u := axis i K
  let v := dualAxis i K
  have f : form v u = 1 := axis_pair i
  have g : form u v = -1 := by rw [skew,f]
  have r := congrArg (fun z => act z u) e
  change act (x i (1:K) * y i 1) u = act (y i (1:K) * x i 1) u at r
  rw [act_mul,act_mul,axis_x,axis_y] at r
  change act (transv u (-1)) (act (transv v 1) u) =
    act (transv v 1) (act (transv u (-1)) u) at r
  rw [transv_fix _ (alt u),transv_act v,transv_act,form_add_r,alt,form_smul_r,f,g] at r
  have n : u ≠ 0 := axis_ne i
  exact n (by simpa using r)

theorem transv_orthogonal {u v : Vec I K} (e : form v u = 0) (s t : K) :
    transv u s * transv v t = transv v t * transv u s := by
  have r := transv_conj (transv v t) u s
  rw [transv_fix _ e] at r
  exact (mul_inv_eq_iff_eq_mul.mp r).symm

variable {p : ℕ} [Fact p.Prime] {L : Type} [Fintype L] [DecidableEq L]
    {ρ : GroupSp I ℚ_[p] →* GroupSp L ℚ_[p]}
    (hr : PreservesRelations ρ) (ct : Continuous ρ) (i : I)

include hr ct i in
theorem PreservesRelations.opposite :
    ∃ u v : Vec L ℚ_[p], form v u ≠ 0 ∧
      (∀ t, transv u t ∈ ρ.range) ∧ (∀ t, transv v t ∈ ρ.range) := by
  obtain ⟨u,a,_,na,e⟩ := hr.family ct i
  let b := swap I (1:ℚ_[p])
  let v := act (ρ b) u
  have f (t : ℚ_[p]) : ρ (y i t) = transv v (-t*a) := by
    rw [← conjugate_x,map_mul,map_mul,map_inv,e,transv_conj]
  have ne : form v u ≠ 0 := by
    intro z
    apply opposite_ne (K := ℚ_[p]) i
    apply hr.inj
    rw [map_mul,map_mul,e,f,transv_orthogonal z]
  refine ⟨u,v,ne,fun t => ⟨x i (t/a),?_⟩,fun t => ⟨y i (-(t/a)),?_⟩⟩
  · rw [e,div_mul_cancel₀ _ na]
  rw [f,neg_neg,div_mul_cancel₀ _ na]

end
end ACSP.Sp.RankOne
