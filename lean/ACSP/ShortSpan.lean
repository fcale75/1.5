import ACSP.SmallVector
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniformly bounded spanning vectors in a lattice

Assume a positive lower bound on the length of every nonzero lattice point.
If all the bounded points lay in a hyperplane, expand the coordinates along
it and contract one transverse coordinate. A Minkowski vector in the new
coordinates would be shorter than the prescribed lower bound.
-/
namespace ACSP.Arithmetic.SmallVector
open Module Matrix
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]


omit [DecidableEq I] in
theorem normalize (p : Submodule ℝ (I → ℝ)) (hp : p ≠ ⊤) :
    ∃ (i : I) (c : I → ℝ), c i = 1 ∧ (∀ j, |c j| ≤ 1) ∧ ∀ x ∈ p, c ⬝ᵥ x = 0 := by
  obtain ⟨φ,hφ,le⟩ := p.exists_le_ker_of_lt_top hp.lt_top
  let b := Pi.basisFun ℝ I
  let a := fun j => φ (b j)
  have eq (x : I → ℝ) : a ⬝ᵥ x = φ x := by
    have h := congrArg φ (b.sum_repr x)
    simpa only [dotProduct,map_sum,map_smul,smul_eq_mul,mul_comm,Pi.basisFun_repr,a,b] using h
  obtain ⟨i,_,bound⟩ := Finset.univ.exists_max_image (fun j => |a j|) Finset.univ_nonempty
  have ni : a i ≠ 0 := by
    intro e
    have az (j) := bound j (Finset.mem_univ _)
    simp only [e,abs_zero,abs_nonpos_iff] at az
    apply hφ
    ext x
    rw [← eq]
    simp [dotProduct,az]
  refine ⟨i,fun j => a j / a i,div_self ni,fun j => ?_,fun x hx => ?_⟩
  · rw [abs_div,div_le_one (abs_pos.mpr ni)]
    exact bound j (Finset.mem_univ _)
  simp only [dotProduct,div_mul_eq_mul_div,← Finset.sum_div]
  change (a ⬝ᵥ x) / a i = 0
  rw [eq,LinearMap.mem_ker.mp (le hx),zero_div]

omit [Nonempty I] in
theorem solve_bound (i : I) (c x : I → ℝ) (hi : c i = 1) (hc : ∀ j, |c j| ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (small : ∀ j, j ≠ i → |x j| ≤ r) :
    |x i| ≤ |c ⬝ᵥ x| + Fintype.card I * r := by
  let S := Finset.univ.erase i
  have b : |∑ j ∈ S, c j*x j| ≤ Fintype.card I * r := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul S _ r ?_).trans ?_
    · intro j hj
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hc j)).trans (small j (Finset.mem_erase.mp hj).1)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) hr
  have t : c ⬝ᵥ x - ∑ j ∈ S, c j*x j = x i := by
    rw [dotProduct,← Finset.sum_erase_add _ _ (Finset.mem_univ i),hi,one_mul,add_sub_cancel_left]
  exact (congrArg abs t.symm).le.trans ((abs_sub _ _).trans (add_le_add_right b _))

theorem compress (f : (I → ℝ) →ₗ[ℝ] (I → ℝ)) (det : f.det ≠ 0)
    {t : ℝ} (ht : 0 < t) (i : I) (c : I → ℝ) (hi : c i = 1) :
    ∃ z : I → ℤ, z ≠ 0 ∧
      let x := f (fun j => (z j : ℝ))
      (∀ j, j ≠ i → |x j| ≤ 2/t) ∧ |c ⬝ᵥ x| ≤ (2/t) * (t ^ Fintype.card I * |f.det|) := by
  let s := t ^ Fintype.card I * f.det
  have ns : s ≠ 0 := mul_ne_zero (pow_ne_zero _ ht.ne') det
  let A := (1 : Matrix I I ℝ).updateRow i (s⁻¹ • c)
  have da : A.det = s⁻¹ := by
    have a : ((1 : Matrix I I ℝ).updateRow i c).det = 1 := by
      simpa [one_apply,hi,show (∑ k, c k • (1 : Matrix I I ℝ) k) = c by
        ext j; simp [Finset.sum_apply,one_apply]] using det_updateRow_sum (1 : Matrix I I ℝ) i c
    unfold A
    rw [det_updateRow_smul,a,mul_one]
  have eq : LinearMap.det ((toLin' (t • A)).comp f) = 1 := by
    rw [LinearMap.det_comp,LinearMap.det_toLin',det_smul,da,mul_right_comm]
    exact mul_inv_cancel₀ ns
  obtain ⟨z,nz,hz⟩ := real _ eq
  refine ⟨z,nz,?_⟩
  intro x
  have a (j : I) : |A j ⬝ᵥ x| ≤ 2 / t := by
    have b := hz j
    rw [LinearMap.comp_apply,toLin'_apply,smul_mulVec,Pi.smul_apply,smul_eq_mul,
      Real.norm_eq_abs,abs_mul,abs_of_pos ht,mul_comm] at b
    exact (le_div_iff₀ ht).mpr b.le
  constructor
  · intro j ne
    have b := a j
    rw [show A j = (1 : Matrix I I ℝ) j from updateRow_ne ne] at b
    simpa [dotProduct,one_apply] using b
  have b := a i
  rw [show A i = s⁻¹ • c from updateRow_self,smul_dotProduct,smul_eq_mul,abs_mul,
    abs_inv,← div_eq_inv_mul,div_le_iff₀ (abs_pos.mpr ns)] at b
  simpa [s,abs_mul,abs_pow,abs_of_pos ht] using b

def points (f : (I → ℝ) →ₗ[ℝ] (I → ℝ)) (C : ℝ) : Set (I → ℝ) :=
  {x | (∃ z : I → ℤ, x = f (fun j => (z j : ℝ))) ∧ ∀ j, |x j| ≤ C}

theorem uniform_span {δ D : ℝ} (pos : 0 < δ) (vol : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : (I → ℝ) →ₗ[ℝ] (I → ℝ),
      f.det ≠ 0 → |f.det| ≤ D →
      (∀ z : I → ℤ, z ≠ 0 → ∃ i, δ ≤ |f (fun j => (z j : ℝ)) i|) →
      Submodule.span ℝ (points f C) = ⊤ := by
  let n : ℝ := Fintype.card I
  have pn : 0 < n := by unfold n; positivity
  let t := (2*n + 2)/δ
  have pt : 0 < t := by unfold t; positivity
  have pr : 0 < 2/t := by positivity
  have h : n * (2/t) < δ := by
    rw [← mul_div_assoc,div_lt_iff₀ pt,show δ * t = 2*n+2 by
      unfold t; rw [mul_div_cancel₀ _ pos.ne']]
    linarith
  have h' : 2/t < δ := by
    rw [div_lt_iff₀ pt,show δ * t = 2*n+2 by unfold t; rw [mul_div_cancel₀ _ pos.ne']]
    linarith
  refine ⟨(2/t)*(t ^ Fintype.card I * D) + δ,by positivity,?_⟩
  intro f det bd low
  by_contra ne
  obtain ⟨i,c,hi,hc,kill⟩ := normalize _ ne
  obtain ⟨z,nz,small,b⟩ := compress f det pt i c hi
  let x := f (fun j => (z j : ℝ))
  have est : |x i| ≤ |c ⬝ᵥ x| + n * (2/t) := solve_bound i c x hi hc pr.le small
  have k : c ⬝ᵥ x = 0 := by
    apply kill x
    apply Submodule.subset_span
    refine ⟨⟨z,rfl⟩,fun j => ?_⟩
    by_cases e : j = i
    · subst j
      exact est.trans (add_le_add (b.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left bd (pow_nonneg pt.le _)) pr.le)) h.le)
    exact ((small j e).trans h'.le).trans (le_add_of_nonneg_left (by positivity))
  rw [k,abs_zero,zero_add] at est
  obtain ⟨j,hj⟩ := low z nz
  by_cases e : j = i
  · subst j; exact h.not_ge (hj.trans est)
  exact h'.not_ge (hj.trans (small j e))


def integralMap (f : (I → ℝ) →ₗ[ℝ] (I → ℝ)) : (I → ℤ) →ₗ[ℤ] (I → ℝ) where
  toFun z := f (fun j => (z j : ℝ))
  map_add' v w := by
    rw [← map_add]
    congr 1
    ext i
    simp
  map_smul' a v := by
    simp only [RingHom.id_apply,← map_zsmul]
    congr 1
    ext i
    simp

def short (f : (I → ℝ) →ₗ[ℝ] (I → ℝ)) (C : ℝ) : Set (I → ℤ) :=
  {z | ∀ i, |integralMap f z i| ≤ C}

omit [DecidableEq I] [Nonempty I] in
theorem round (f : (I → ℝ) →ₗ[ℝ] (I → ℝ)) {C : ℝ}
    (h : Submodule.span ℝ (points f C) = ⊤) (x : I → ℝ) :
    ∃ z ∈ Submodule.span ℤ (short f C), ∀ i, |x i - integralMap f z i| ≤ Fintype.card I * C := by
  classical
  obtain ⟨s,sub,hs,lin⟩ := exists_linearIndependent ℝ (points f C)
  have sp : ⊤ ≤ Submodule.span ℝ (Set.range (Subtype.val : s → I → ℝ)) := by
    simpa only [Subtype.range_coe,hs,h] using (le_refl (⊤ : Submodule ℝ (I → ℝ)))
  let b := Basis.mk lin sp
  let _ := FiniteDimensional.fintypeBasisIndex b
  have card : Fintype.card I = Fintype.card s := by
    simpa using finrank_eq_card_basis b
  have hb (j : s) : b j ∈ points f C := by
    rw [show b j = j.val from Basis.mk_apply lin sp j]
    exact sub j.property
  choose u hu using fun j : s => (hb j).1
  have eq (j) : integralMap f (u j) = b j := (hu j).symm
  have su (j) : u j ∈ short f C := fun i => by rw [eq]; exact (hb j).2 i
  let a := fun j => b.repr x j
  let z := ∑ j, ⌊a j⌋ • u j
  refine ⟨z,Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (su j))),?_⟩
  have rem : x - integralMap f z = ∑ j, Int.fract (a j) • b j := by
    unfold z
    simp only [map_sum,map_smul,eq,Int.fract,sub_smul,Int.cast_smul_eq_zsmul,Finset.sum_sub_distrib]
    rw [show ∑ j, a j • b j = x from b.sum_repr x]
  intro i
  rw [← Pi.sub_apply,rem,Finset.sum_apply,card]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have ht := Finset.sum_le_card_nsmul Finset.univ (fun j => |(Int.fract (a j) • b j) i|) C
    (fun j _ => by
      rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (Int.fract_nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans ((hb j).2 i))
  simpa only [Finset.card_univ,nsmul_eq_mul] using ht

theorem uniform_generators {δ D : ℝ} (pos : 0 < δ) (vol : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : (I → ℝ) →ₗ[ℝ] (I → ℝ),
      f.det ≠ 0 → |f.det| ≤ D →
      (∀ z : I → ℤ, z ≠ 0 → ∃ i, δ ≤ |integralMap f z i|) →
      Submodule.span ℤ (short f C) = ⊤ := by
  obtain ⟨R,pR,b⟩ := uniform_span (I := I) pos vol
  have nonneg : 0 ≤ (Fintype.card I : ℝ) * R := by positivity
  refine ⟨Fintype.card I * R + R,by positivity,?_⟩
  intro f det bd low
  refine top_unique (fun z _ => ?_)
  obtain ⟨u,hu,h⟩ := round f (b f det bd low) (integralMap f z)
  have a : short f R ⊆ short f (Fintype.card I * R + R) :=
    fun _ hx i => (hx i).trans (le_add_of_nonneg_left nonneg)
  have c : z-u ∈ short f (Fintype.card I * R + R) := by
    intro i
    rw [map_sub,Pi.sub_apply]
    exact (h i).trans (le_add_of_nonneg_right pR.le)
  exact sub_add_cancel z u ▸ Submodule.add_mem _ (Submodule.subset_span c)
    (Submodule.span_mono a hu)


omit [DecidableEq I] [Fintype I] [Nonempty I] in
theorem residue_inj {δ C : ℝ} {m : ℕ} (hm : C + C < m * δ)
    (f : (I → ℝ) →ₗ[ℝ] (I → ℝ))
    (low : ∀ z : I → ℤ, z ≠ 0 → ∃ i, δ ≤ |integralMap f z i|) :
    Set.InjOn (fun z : I → ℤ => fun j => (z j : ZMod m)) (short f C) := by
  intro u hu v hv eq
  have div (i : I) : (m : ℤ) ∣ v i - u i :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrFun eq i)
  choose z hz using div
  have sub : v - u = (m : ℤ) • z := funext hz
  by_contra ne
  have nz : z ≠ 0 := by
    intro h
    rw [h,smul_zero,sub_eq_zero] at sub
    exact ne sub.symm
  obtain ⟨i,hi⟩ := low z nz
  have a : |integralMap f (v-u) i| ≤ C + C := by
    rw [map_sub,Pi.sub_apply]
    exact (abs_sub _ _).trans (add_le_add (hv i) (hu i))
  rw [sub,map_smul,Pi.smul_apply,← Int.cast_smul_eq_zsmul ℝ,Int.cast_natCast,
    smul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg m)] at a
  exact hm.not_ge ((mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg m)).trans a)

theorem bounded_tuple {δ D : ℝ} (pos : 0 < δ) (vol : 0 < D) :
    ∃ (C : ℝ) (m : ℕ), 0 < C ∧ 0 < m ∧ ∀ f : (I → ℝ) →ₗ[ℝ] (I → ℝ),
      f.det ≠ 0 → |f.det| ≤ D →
      (∀ z : I → ℤ, z ≠ 0 → ∃ i, δ ≤ |integralMap f z i|) →
      ∃ u : (I → ZMod m) → I → ℤ, Submodule.span ℤ (Set.range u) = ⊤ ∧
        ∀ j i, |integralMap f (u j) i| < C := by
  obtain ⟨C,pC,b⟩ := uniform_generators (I := I) pos vol
  obtain ⟨m,hm⟩ := exists_nat_gt ((C+C)/δ)
  have pm : 0 < m := by exact_mod_cast (lt_trans (by positivity : 0 < (C+C)/δ) hm)
  refine ⟨C+1,m,by positivity,pm,?_⟩
  intro f det bd low
  let r := fun z : I → ℤ => fun j => (z j : ZMod m)
  have inj := residue_inj ((div_lt_iff₀ pos).mp hm) f low
  have lift (j) : ∃ z ∈ short f C, ∀ x ∈ short f C, r x = j → z = x := by
    by_cases h : ∃ z ∈ short f C, r z = j
    · obtain ⟨z,hz,rfl⟩ := h
      exact ⟨z,hz,fun x hx he => inj hz hx he.symm⟩
    refine ⟨0,?_,fun x hx he => False.elim (h ⟨x,hx,he⟩)⟩
    intro i
    simpa using pC.le
  choose u hu hr using lift
  refine ⟨u,top_unique ?_,fun j i => (hu j i).trans_lt (lt_add_one _)⟩
  rw [← b f det bd low]
  exact Submodule.span_mono (fun x hx => ⟨r x,hr _ x hx rfl⟩)

end ACSP.Arithmetic.SmallVector
