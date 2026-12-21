import ACSP.DivisionUnitEquation

/-! # The unit translates give a finite Fourier expansion on each shell -/
namespace ACSP.OddDivision
open NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {A : Type} [NormedDivisionRing A] [StarRing A] [Algebra (v.adicCompletion F) A]
    (C : QuaternionModel (v.adicCompletion F) A) {k : Type} [Field k]
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
variable (norm : ∀ x, ‖x‖ = C.absolute x)

include norm in
theorem finite_shell_cover [ProperSpace A] (j : ℕ) :
    ∃ (n : ℕ) (x : Fin n → shell C j) (p : shell C j → Fin n),
      ∀ y, ‖y.val - (x (p y)).val‖ < 1 := by
  classical
  have tb : TotallyBounded (shell C j) := by
    by_cases he : (shell C j).Nonempty
    · obtain ⟨x,hx⟩ := he
      apply (isCompact_closedBall (0:A) ‖x‖).totallyBounded.subset
      intro y hy
      rw [Metric.mem_closedBall,dist_zero_right,norm,norm]
      apply Real.sqrt_le_sqrt
      rw [Valued.toNormedField.norm_le_iff]
      exact le_of_eq (Eq.trans hy (Eq.symm hx))
    rw [Set.not_nonempty_iff_eq_empty.mp he]
    exact isCompact_empty.totallyBounded
  obtain ⟨t,sub,fin,cover⟩ := Metric.finite_approx_of_totallyBounded tb 1 zero_lt_one
  let _ := fin.fintype
  let e := Fintype.equivFin t
  let x (i : Fin (Fintype.card t)) : shell C j := ⟨_,sub (e.symm i).property⟩
  have pick (y : shell C j) : ∃ i, ‖y.val - (x i).val‖ < 1 := by
    obtain ⟨z,hz,near⟩ := Set.mem_iUnion₂.mp (cover y.property)
    refine ⟨e ⟨z,hz⟩,?_⟩
    rw [Metric.mem_ball,dist_eq_norm] at near
    simpa only [x,Equiv.symm_apply_apply] using near
  choose p hp using pick
  exact ⟨_,x,p,hp⟩

include norm in
theorem nearby_phase (ψ : Kᵥ →+ Additive kˣ) (triv : ∀ t ∈ Oᵥ, ψ t = 0)
    (u : Aˣ) (hu : localUnit C u) (x y : A) (near : ‖x-y‖ < 1) :
    phase C ψ u.val x = phase C ψ u.val y := by
  have small : Valued.v (C.nrd (u.val * (x-y))) < WithZero.exp (2:ℤ) := by
    rw [C.nrd_mul,map_mul,show Valued.v (C.nrd u.val) = 1 from hu,one_mul]
    apply lt_trans (b := 1)
    · rw [← Valued.toNormedField.norm_lt_one_iff]
      have t := pow_lt_one₀ (norm_nonneg _) near (by decide : 2 ≠ 0)
      rwa [norm,absolute,Real.sq_sqrt (norm_nonneg _)] at t
    rw [← WithZero.exp_zero (M := ℤ),WithZero.exp_lt_exp]
    decide
  have e := triv _ (reducedTrace_integral C _ small)
  rw [mul_sub,reducedTrace_sub,map_sub,sub_eq_zero] at e
  unfold phase
  rw [e]

include norm in
theorem finite_fourier [ProperSpace A] (j : ℕ)
    (ψ : Kᵥ →+ Additive kˣ) (triv : ∀ t ∈ Oᵥ, ψ t = 0)
    (T : (shell C j → k) →ₗ[k] k) :
    ∃ (n : ℕ) (x : Fin n → shell C j) (w : Fin n → k),
      ∀ u : Aˣ, localUnit C u →
        T (fun y => phase C ψ u.val y.val - phase C ψ 1 y.val) =
          ∑ i, w i * (phase C ψ u.val (x i).val - phase C ψ 1 (x i).val) := by
  classical
  obtain ⟨n,x,p,hp⟩ := finite_shell_cover C norm j
  let ind (i : Fin n) (y : shell C j) : k := if p y = i then 1 else 0
  refine ⟨n,x,fun i => T (ind i),fun u hu => ?_⟩
  let f (y : shell C j) := phase C ψ u.val y.val - phase C ψ 1 y.val
  have one : localUnit C 1 := by simp [localUnit,nrd]
  have eq : f = ∑ i, f (x i) • ind i := by
    funext y
    rw [Finset.sum_apply,Finset.sum_eq_single (p y)]
    · simp only [Pi.smul_apply,ind,ite_true,smul_eq_mul,mul_one]
      exact congrArg₂ (· - ·) (nearby_phase C norm ψ triv u hu _ _ (hp y))
        (nearby_phase C norm ψ triv 1 one _ _ (hp y))
    · intro i _ ne
      simp [ind,Ne.symm ne]
    simp
  change T f = ∑ i, T (ind i) * f (x i)
  conv => lhs; rw [eq,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

end
end ACSP.OddDivision
