import ACSP.IntegralTwist
import ACSP.TranslationDifference

/-!
# Detecting movement one step beyond the integral subgroup

If all upper shears with parameter in π⁻¹ O fix a spherical vector,
the elementary Weyl word supplies the dilation by π⁻¹. Repeated
conjugation gives all upper shears. Strong approximation then makes
an automorphic function constant.
-/
namespace ACSP.Sp.Line
open Matrix Filter Topology ClassSet Balls
noncomputable section
variable {P T k : Type} [Field P] [Group T] [Field k]
    {O : Subring P} (π : Pˣ)

theorem move_diag (a : Pˣ) (r : P) : diag a * n r = n (a.val^2*r) * diag a := by
  apply Subtype.ext
  change (diag a).val * (n r).val = (n _).val * (diag a).val
  simp [diag,n]
  rw [sq,mul_right_comm _ r, mul_assoc a.val, mul_inv_cancel₀ a.ne_zero,mul_one]

theorem generate_step (val : ∀ z : P, z ∈ O ∨ z⁻¹ ∈ O)
    (int : π.val ∈ O) (large : ∀ r : P, ∃ m : ℕ, (π.val^2)^m*r ∈ O)
    (H : Subgroup (SL P)) (sub : integralMatrices O ≤ H)
    (up : ∀ r ∈ O, n (π.inv*r) ∈ H) : H = ⊤ := by
  have hw : weyl P ∈ H := sub (by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [weyl])
  have hu : n (-π.inv) ∈ H := by simpa using up (-1) (O.neg_mem O.one_mem)
  have hl : nOpp π.val ∈ H := sub (by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [nOpp,int])
  have hd : diag π⁻¹ ∈ H := by
    have w : diag π⁻¹ * weyl P ∈ H := by
      rw [← weyl_word]
      exact H.mul_mem (H.mul_mem hu hl) hu
    simpa using H.mul_mem w (H.inv_mem hw)
  have shear (r : P) : n r ∈ H := by
    obtain ⟨m,hm⟩ := large r
    have h : n ((π.val^2)^m*r) ∈ H := sub (by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [n,hm])
    clear hm
    induction m with
    | zero => simpa using h
    | succ m ih =>
      have eq : (π.val^2)^m*r = π.inv^2*((π.val^2)^(m+1)*r) := by
        rw [pow_succ' (π.val^2) m,mul_assoc (π.val^2),← mul_assoc,← mul_pow,π.inv_val,one_pow,one_mul]
      apply ih
      have e := H.mul_mem hd h
      rw [move_diag,show (π⁻¹).val = π.inv from rfl,← eq] at e
      simpa using H.mul_mem e (H.inv_mem hd)
  have lower (r : P) : nOpp r ∈ H := by
    have e : weyl P * nOpp r = n (-r) * weyl P := by
      apply Subtype.ext
      change (weyl P).val * (nOpp r).val = (n (-r)).val * (weyl P).val
      simp [weyl,nOpp,n]
    have h : weyl P * nOpp r ∈ H := by rw [e]; exact H.mul_mem (shear _) hw
    simpa using H.mul_mem (H.inv_mem hw) h
  have diag_mem (a : Pˣ) : diag a ∈ H := by
    have h : diag a * weyl P ∈ H := by
      rw [← weyl_word]
      exact H.mul_mem (H.mul_mem (shear _) (lower _)) (shear _)
    simpa using H.mul_mem h (H.inv_mem hw)
  apply top_unique
  intro g _
  obtain ⟨h,mem,hg⟩ := upper_by_integral val g
  obtain ⟨r,t,e⟩ := upper_triangular hg
  have gh : g*h ∈ H := by rw [e]; exact H.mul_mem (shear _) (diag_mem _)
  simpa using H.mul_mem gh (H.inv_mem (sub mem))

variable [TopologicalSpace T] {Δ : Subgroup T} {i : SL P →* T} {b : T → k}

theorem spherical_moved (val : ∀ z : P, z ∈ O ∨ z⁻¹ ∈ O)
    (int : π.val ∈ O) (large : ∀ r : P, ∃ m : ℕ, (π.val^2)^m*r ∈ O)
    (strong : Dense {t : T | ∃ δ ∈ Δ, ∃ g, t = δ * i g})
    (hb : b ∈ functions k Δ) (var : Varies b)
    (fixed : ∀ g ∈ integralMatrices O, right k (i g) b = b) :
    ∃ r ∈ O, right k (i (n (π.inv*r))) b ≠ b := by
  by_contra! all
  let H := (periods b).comap i
  have full : H = ⊤ := generate_step π val int large H
    (fun g hg t => congrFun (fixed g hg) t)
    (fun r hr t => congrFun (all r hr) t)
  have same (t : T) : b t = b 1 := by
    obtain ⟨_,hz,δ,hδ,g,rfl⟩ := strong.inter_open_nonempty _
      (hb.1.isOpen_fiber (b t)) ⟨t,rfl⟩
    have hg : g ∈ H := by rw [full]; exact Subgroup.mem_top _
    have one : b (1 * i g) = b 1 := hg 1
    rw [one_mul] at one
    exact (show b (δ*i g) = b t from hz).symm.trans ((hb.2 δ hδ _).trans one)
  obtain ⟨t,u,ne⟩ := var
  exact ne ((same t).trans (same u).symm)

end
end ACSP.Sp.Line
