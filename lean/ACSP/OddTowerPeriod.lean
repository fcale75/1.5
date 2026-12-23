import ACSP.OddTowerOrigin
import ACSP.OddTowerWeyl

/-!
# Uniformity of the periods, directly from rank one

A translation by d on the slice uᵢ = b is the Levi matrix with entry
s = d/b. A failure of this period gives a frequency of the j-th Weyl
transform where ψ(d · 2c vⱼ) is nontrivial. The parameter b cancels.
The support bound for that single transformed vector works on every
slice. No formula for a Fourier transform is needed for this step.
-/
namespace ACSP.Sp.PlaneTest
open Matrix Frequency Filter Topology
open scoped Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] {P k V : Type*} [Field P] [Field k] [AddCommGroup V] [Module k V]
    [TopologicalSpace P] [IsTopologicalRing P]
    {ψ : P → kˣ} (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (ρ : GroupSp I P →* V ≃ₗ[k] V) (c : P) (i₀ : I)

include add in
omit [Fintype I] [DecidableEq I] in
theorem uniform_phase (lc : IsLocallyConstant ψ) {K : Set ((I → P))} (cp : IsCompact K)
    (j : I) :
    ∀ᶠ d in 𝓝 (0 : P), ∀ v ∈ K, ψ (d * (2*c*v j)) = 1 := by
  let f := fun p : P × (I → P) => p.1 * (2*c*p.2 j)
  have cf : Continuous f := by unfold f; fun_prop
  have sub : ({0} : Set P) ×ˢ K ⊆ {p | (ψ ∘ f) p = 1} := by
    rintro ⟨a,v⟩ ⟨(rfl : a = 0),_⟩
    simp [f,Duality.zero add]
  obtain ⟨U,W,op,_,z,subW,inside⟩ := generalized_tube_lemma isCompact_singleton cp
    ((lc.comp_continuous cf).isOpen_fiber 1) sub
  filter_upwards [op.eventually_mem (z (Set.mem_singleton 0))] with d hd v hv
  exact inside (show (d,v) ∈ U ×ˢ W from ⟨hd,subW hv⟩)

theorem box {W : Type*} (f : Off I P → W)
    (period : ∀ᶠ d in 𝓝 (0 : P), ∀ (i j : I), i ≠ j →
      ∀ u v : Off I P, u.val i ≠ 0 →
        v.val = Function.update u.val j (u.val j+d) → f u = f v) :
    Uniform f := by
  obtain ⟨U,nb,good⟩ := period.exists_mem
  have cont : Continuous (fun p : P × P => p.1 - p.2) := continuous_fst.sub continuous_snd
  have near := (cont.tendsto ((0:P),0)).eventually (eventually_mem_set.mpr
    (show U ∈ 𝓝 ((0:P)-0) by rwa [sub_zero]))
  obtain ⟨B,b,C,c',diff⟩ := mem_nhds_prod_iff.mp near
  refine ⟨B ∩ C,inter_mem b c',fun u v hu hv i ni hi => ?_⟩
  have eq (S : Finset I) (w : Off I P) (hw : ∀ j, w.val j ∈ B ∩ C)
      (wi : w.val i = u.val i) (other : ∀ j ∉ S, w.val j = v.val j) : f w = f v := by
    induction S using Finset.induction_on generalizing w with
    | empty =>
      have e : w = v := Subtype.ext (funext (fun j => other j (by simp)))
      rw [e]
    | @insert j S out ih =>
      by_cases h : i = j
      · subst j
        apply ih w hw wi
        intro r hr
        by_cases ri : r = i
        · subst r; exact wi.trans hi
        exact other r (by simp [ri,hr])
      let y := Function.update w.val j (v.val j)
      have yi : y i = u.val i := (Function.update_of_ne h _ _).trans wi
      have ny : y ≠ 0 := fun z => ni (yi.symm.trans (congrFun z i))
      have hy (r : I) : y r ∈ B ∩ C := by
        by_cases e : r = j
        · subst r; simpa [y] using hv j
        · simpa [y,e] using hw r
      have hd : v.val j - w.val j ∈ U :=
        diff (show (v.val j,w.val j) ∈ B ×ˢ C from ⟨(hv j).1,(hw j).2⟩)
      have step := good _ hd i j h w ⟨y,ny⟩ (wi.symm ▸ ni) (by simp [y])
      refine step.trans (ih _ hy yi ?_)
      intro r hr
      by_cases e : r = j
      · subst r; exact Function.update_self _ _ _
      exact (Function.update_of_ne e _ _).trans (other r (by simp [e,hr]))
  exact eq Finset.univ u hu rfl (by simp)

variable [IsAlgClosed k]

theorem uniform_slices (O : Subring P) [CompactSpace O]
    (valuation : ∀ z : P, z ∈ O ∨ z⁻¹ ∈ O)
    (conductor : ∀ z, (∀ u : O, ψ (z * u.val) = 1) → z ∈ O)
    (lc : IsLocallyConstant ψ) (nt : ∃ y, ψ y ≠ 1)
    {t : P} (ht : t ≠ 0) (lim : Tendsto (fun m : ℕ => t^m) atTop (𝓝 0))
    (smooth : ∀ x : V, IsLocallyConstant (fun g => ρ g x))
    (per : LocalPeriods (ρ.comp (N I P).subtype))
    (low : Low (ρ.comp (N I P).subtype) (pairing (I := I) add)) (nc : c ≠ 0)
    (stab : StabTrivial add ρ c i₀) (x : V) :
    Uniform (fun u : Off I P => atPoint add ρ c i₀ u.val u.property x) := by
  let y := fun j => ρ (exchange P j) x
  have all : ∀ᶠ d in 𝓝 (0:P), ∀ j : I, ∀ v : (I → P), v ≠ 0 →
      frequency add ρ (point c v) (y j) → ψ (d * (2*c*v j)) = 1 := by
    apply eventually_all.mpr
    intro j
    obtain ⟨K,cp,_,bound⟩ := support add ρ c i₀ O valuation conductor ht lim (y j) (smooth _) nc
    filter_upwards [uniform_phase add c lc cp j] with d small v nv occ
    exact small v (bound v nv ((atPoint_ne add ρ c i₀ v nv _).mpr occ))
  apply box
  filter_upwards [all] with d hd i j h u v ni eq
  let s := d / u.val i
  have dist : s * u.val i = d := div_mul_cancel₀ _ ni
  let A := shift h s
  have moved : A.valᵀ *ᵥ u.val = v.val := by rw [shift_column,dist,eq]
  have e : atPoint add ρ c i₀ u.val u.property (ρ (levi A) x) =
      atPoint add ρ c i₀ v.val v.property x := by
    rw [eval_levi add ρ c i₀ stab]
    have same (a b : (I → P)) (na : a ≠ 0) (nb : b ≠ 0) (e : a = b) :
        atPoint add ρ c i₀ a na x = atPoint add ρ c i₀ b nb x := by subst b; rfl
    exact same _ _ _ _ moved
  by_contra ne
  have occ : frequency add ρ (point c u.val) (ρ (levi A) x - x) := by
    apply (atPoint_ne add ρ c i₀ u.val u.property _).mp
    rw [map_sub,e,sub_ne_zero]
    exact Ne.symm ne
  obtain ⟨w,nw,fw,bad⟩ := period_witness add ρ nt per low h nc ni s x occ
  exact bad (by rw [dist]; exact hd j w nw fw)

end ACSP.Sp.PlaneTest

