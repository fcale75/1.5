import ACSP.PrincipalSeries

/-!
# Reading off the inducing characters

Evaluation at a compact element where the eigenfunction does not
vanish forces the transformed trace matrix to be upper triangular.
Its diagonal entries are the original parameters in some order.
-/
namespace ACSP.Picard
open Matrix
open scoped Matrix

variable {F I : Type*} [Field F] [Fintype I] [LinearOrder I]

theorem triangular_parameters (a : I → F) (regular : Function.Injective a)
    (C : GL I F) (M : Matrix I I F) (e : M * C.val = C.val * diagonal a)
    (tri : ∀ i j, i < j → M j i = 0) :
    ∃ σ : Equiv.Perm I, ∀ i, M i i = a (σ i) := by
  classical
  have each (r : I) : ∃ j, M j j = a r := by
    let S := Finset.univ.filter (fun i => C.val i r ≠ 0)
    have ne : S.Nonempty := by
      by_contra empty
      have col (i) : C.val i r = 0 := by
        by_contra nz
        exact empty ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩⟩
      have bad := congrArg (fun B : Matrix I I F => B r r) C.inv_val
      simp [mul_apply,col] at bad
    let j := S.max' ne
    have nz : C.val j r ≠ 0 := (Finset.mem_filter.mp (S.max'_mem ne)).2
    have h : (M * C.val) j r = M j j * C.val j r := by
      rw [mul_apply,Finset.sum_eq_single j]
      · intro i _ ij
        rcases ij.lt_or_gt with lt|gt
        · rw [tri _ _ lt,zero_mul]
        by_cases z : C.val i r = 0
        · rw [z,mul_zero]
        exact (gt.not_ge (Finset.le_max' S i (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,z⟩))).elim
      · simp
    rw [e,mul_diagonal] at h
    exact ⟨j,mul_right_cancel₀ nz (h.symm.trans (mul_comm _ _))⟩
  choose f hf using each
  have inj : Function.Injective f := by
    intro r s h
    apply regular
    rw [← hf r,← hf s,h]
  let σ := Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  refine ⟨σ.symm,fun i => ?_⟩
  have h : M (σ (σ.symm i)) (σ (σ.symm i)) = a (σ.symm i) := hf _
  rwa [σ.apply_symm_apply] at h

variable {t : ℕ} [Fact t.Prime] {k V G T : Type*} [Field k] [Group G] [CommGroup T]
    [AddCommGroup V] [Module k V] [TopologicalSpace G] [TopologicalSpace T]
    {ρ : G →* V ≃ₗ[k] V} {U : Subgroup G} {τ : T →* G} {K : Set G} {x : V}
    {ψ : ZMod t → kˣ}

theorem Induced.parameters (B : Induced ρ U τ K x)
    (add : ∀ z w, ψ (z+w) = ψ z * ψ w) (nt : ∃ z, ψ z ≠ 1)
    (a : I → ZMod t) (regular : Function.Injective a)
    (level : Matrix I I (ZMod t) → G) (diag : I → ZMod t → T)
    (upper : ∀ i j, i < j → level (single i j 1) ∈ U)
    (tor : ∀ i z, level (single i i z) = τ (diag i z))
    (action : ∀ h ∈ K, ∃ C : GL I (ZMod t), ∀ X,
      ρ (h⁻¹ * level X * h) x =
        (ψ (trace (diagonal a * (C.inv * X * C.val))) : k) • x) :
    ∃ σ : Equiv.Perm I, ∀ i z, B.χ (diag i z) = ψ (z * a (σ i)) := by
  obtain ⟨h,hh,nz⟩ := B.witness
  obtain ⟨C,act⟩ := action h hh
  let M := C.val * diagonal a * C.inv
  have value (i j : I) (z : ZMod t) :
      B.f x (level (single i j z) * h) = (ψ (z * M j i) : k) * B.f x h := by
    let X := single i j z
    have e := B.equiv x (h⁻¹ * level X * h) h
    rw [← mul_assoc h,mul_inv_cancel_left,act,map_smul,Pi.smul_apply,smul_eq_mul,
      ← Matrix.mul_assoc (diagonal a),trace_mul_cycle,
      ← Matrix.mul_assoc,trace_mul_comm _ X,show X = single i j z from rfl,trace_single_mul,smul_eq_mul] at e
    exact e.symm
  have tri (i j) (lt : i < j) : M j i = 0 := by
    have e := value i j 1
    rw [B.unip _ (upper _ _ lt),one_mul] at e
    apply injective add nt
    rw [Duality.zero add]
    exact Units.ext (mul_right_cancel₀ nz (e.symm.trans (one_mul _).symm))
  have eq : M * C.val = C.val * diagonal a := by
    unfold M
    rw [Matrix.mul_assoc,C.inv_val,Matrix.mul_one]
  obtain ⟨σ,hσ⟩ := triangular_parameters a regular C M eq tri
  refine ⟨σ,fun i z => ?_⟩
  have e := value i i z
  rw [tor,B.torus,hσ] at e
  exact Units.ext (mul_right_cancel₀ nz e)

end ACSP.Picard
