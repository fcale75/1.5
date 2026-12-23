import ACSP.OddTowerFiber
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Local constancy away from zero

For a fixed nonzero column u choose d with dᵀu = 1. Near u the matrix
A = 1 + d (v-u)ᵀ is invertible and Aᵀu = v. The corresponding Levi
element fixes any prescribed smooth vector for v sufficiently near u.
-/
namespace ACSP.Sp.PlaneTest
open Matrix Filter Topology
open scoped Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] {P k V : Type*} [Field P] [Field k] [AddCommGroup V] [Module k V]
    [TopologicalSpace P] [IsTopologicalRing P] [ContinuousInv₀ P] [T1Space P]
    {ψ : P → kˣ} (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (ρ : GroupSp I P →* V ≃ₗ[k] V) (c : P) (i₀ : I)

theorem levi_near (x : V) (smooth : IsLocallyConstant (fun g => ρ g x)) :
    ∀ᶠ B in 𝓝 (1 : Matrix I I P), ∃ A : GL I P, A.val = B ∧ ρ (levi A) x = x := by
  have op := smooth.isOpen_fiber x
  obtain ⟨U,hU,pre⟩ := isOpen_induced_iff.mp op
  have one : (1 : Matrix (I ⊕ I) (I ⊕ I) P) ∈ U := by
    change (1 : GroupSp I P) ∈ Subtype.val ⁻¹' U
    rw [pre]
    simp
  let f := fun B : Matrix I I P => fromBlocks B 0 0 B⁻¹ᵀ
  have ci : ContinuousAt (fun B : Matrix I I P => B⁻¹) 1 := by
    apply continuousAt_matrix_inv
    rw [det_one,Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero
  have cf : ContinuousAt f 1 := by
    let g := fun p : Matrix I I P × Matrix I I P => fromBlocks p.1 0 0 p.2ᵀ
    have cg : Continuous g := by unfold g; fun_prop
    exact cg.continuousAt.comp (continuousAt_id.prodMk_nhds ci)
  have inU : f 1 ∈ U := by simpa [f] using one
  have det : ContinuousAt (fun B : Matrix I I P => B.det) 1 := continuous_id.matrix_det.continuousAt
  filter_upwards [cf.eventually (hU.eventually_mem inU),det.eventually_ne (by simp : (1 : Matrix I I P).det ≠ 0)]
    with B hb nz
  obtain ⟨A,rfl⟩ := (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr nz)
  refine ⟨A,rfl,?_⟩
  change levi A ∈ {g | ρ g x = x}
  rw [← pre]
  unfold f at hb
  rw [← Matrix.coe_units_inv] at hb
  exact hb

theorem nearby (x : V) (smooth : IsLocallyConstant (fun g => ρ g x))
    (u : I → P) (nu : u ≠ 0) :
    ∀ᶠ v in 𝓝 u, ∃ A : GL I P, A.valᵀ *ᵥ u = v ∧ ρ (levi A) x = x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nu
  let d : I → P := Pi.single i ((u i)⁻¹)
  have e : d ⬝ᵥ u = 1 := by unfold d; rw [single_dotProduct,inv_mul_cancel₀ hi]
  let f := fun v => (1 : Matrix I I P) + vecMulVec d (v-u)
  have cf : Continuous f := by unfold f; fun_prop
  have lim : Tendsto f (𝓝 u) (𝓝 1) := by
    have h : f u = 1 := by ext a b; simp [f,vecMulVec_apply]
    exact h ▸ cf.tendsto u
  filter_upwards [lim.eventually (levi_near ρ x smooth)] with v hv
  obtain ⟨A,ha,fix⟩ := hv
  refine ⟨A,?_,fix⟩
  rw [ha]
  unfold f
  rw [transpose_add,transpose_one,transpose_vecMulVec,add_mulVec,one_mulVec,outer,
    e,one_smul,add_sub_cancel]

theorem local_constancy (x : V) (smooth : IsLocallyConstant (fun g => ρ g x))
    (stab : StabTrivial add ρ c i₀) :
    IsLocallyConstant (fun u : {z : I → P // z ≠ 0} => atPoint add ρ c i₀ u.val u.property x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro u
  filter_upwards [(continuous_subtype_val.tendsto u).eventually (nearby ρ x smooth u.val u.property)]
    with v hv
  obtain ⟨A,ha,fix⟩ := hv
  have e := eval_levi add ρ c i₀ stab u.val u.property A x
  rw [fix] at e
  obtain ⟨v,nv⟩ := v
  change A.valᵀ *ᵥ u.val = v at ha
  subst v
  exact e.symm

section Support
omit [ContinuousInv₀ P] [T1Space P]

theorem small_diagonal (O : Subring P) [CompactSpace O]
    {t : P} (lim : Tendsto (fun m : ℕ => t^m) atTop (𝓝 0))
    (x : V) (smooth : IsLocallyConstant (fun g => ρ g x)) :
    ∀ᶠ m : ℕ in atTop, ∀ i : I, ∀ a : O,
      ρ (upper (single i i (t^m * a.val)) (transpose_single _ _ _)) x = x := by
  apply eventually_all.mpr
  intro i
  let f := fun p : P × O => single i i (p.1 * p.2.val)
  have cf : Continuous f := by
    have e : f = fun p : P × O => (p.1 * p.2.val) • (single i i (1 : P)) := by
      funext p
      simp [f,Matrix.smul_single]
    rw [e]
    fun_prop
  have sym (p) : (f p).IsSymm := transpose_single _ _ _
  have lc : IsLocallyConstant (fun p => ρ (upper (f p) (sym p)) x) :=
    smooth.comp_continuous (continuous_subtype_val.comp (continuous_n cf sym))
  have sub : ({0} : Set P) ×ˢ (Set.univ : Set O) ⊆ {p | ρ (upper (f p) (sym p)) x = x} := by
    rintro ⟨s,y⟩ ⟨(rfl : s = 0),_⟩
    have h : upper (f (0,y)) (sym _) = 1 := by
      apply Subtype.ext
      change fromBlocks 1 (single i i (0*y.val)) 0 1 = 1
      simp
    simp [h]
  obtain ⟨U,W,op,_,z,all,inside⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (lc.isOpen_fiber x) sub
  filter_upwards [lim.eventually (op.eventually_mem (z (Set.mem_singleton 0)))] with m hm a
  exact inside (show (t^m,a) ∈ U ×ˢ W from ⟨hm,all (Set.mem_univ _)⟩)

theorem support (O : Subring P) [CompactSpace O]
    (valuation : ∀ z : P, z ∈ O ∨ z⁻¹ ∈ O)
    (conductor : ∀ z, (∀ u : O, ψ (z * u.val) = 1) → z ∈ O)
    {t : P} (ht : t ≠ 0) (lim : Tendsto (fun m : ℕ => t^m) atTop (𝓝 0))
    (x : V) (smooth : IsLocallyConstant (fun g => ρ g x)) (nc : c ≠ 0) :
    ∃ K : Set (I → P), IsCompact K ∧ 0 ∈ K ∧
      ∀ u (nu : u ≠ 0), atPoint add ρ c i₀ u nu x ≠ 0 → u ∈ K := by
  obtain ⟨m,fix⟩ := (small_diagonal ρ O lim x smooth).exists
  let d := t^m * c
  have nd : d ≠ 0 := mul_ne_zero (pow_ne_zero _ ht) nc
  let B := (O : Set P) ∪ (fun z : P => d⁻¹*z) '' (O : Set P)
  have cp : IsCompact (O : Set P) := isCompact_iff_compactSpace.mpr inferInstance
  have cb : IsCompact B := cp.union (cp.image (continuous_const.mul continuous_id))
  refine ⟨Set.univ.pi (fun _ : I => B),isCompact_univ_pi (fun _ => cb),
    fun _ _ => Or.inl O.zero_mem,?_⟩
  intro u nu nz i _
  have inside : d * u i * u i ∈ O := by
    apply conductor
    intro a
    have e := eval_shear add ρ c i₀ u nu (single i i (t^m * a.val))
      (transpose_single _ _ _) x
    rw [fix i a,trace_mul_comm,trace_single_mul,smul_eq_mul] at e
    have h : t^m * a.val * point c u i i = d * u i * u i * a.val := by
      simp only [point,of_apply,d]
      ring
    rw [h] at e
    apply Units.ext
    exact smul_left_injective k nz (e.symm.trans (one_smul k _).symm)
  rcases valuation (u i) with h|h
  · exact Or.inl h
  by_cases z : u i = 0
  · exact Or.inl (z.symm ▸ O.zero_mem)
  have mem := O.mul_mem inside h
  rw [mul_assoc _ (u i) (u i)⁻¹,mul_inv_cancel₀ z,mul_one] at mem
  exact Or.inr ⟨d*u i,mem,inv_mul_cancel_left₀ nd _⟩

end Support

end ACSP.Sp.PlaneTest

