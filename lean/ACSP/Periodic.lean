import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# A periodic operator on a quotient with a distinguished vector

Suppose every nonzero subspace stable under the ambient abelian group
contains x. Then a locally periodic element T acts by a scalar if the
periods are invertible in k. Its eigenspace contains x. The image of
T minus the eigenvalue cannot also contain x, since that would give
a nontrivial Jordan block.
-/
namespace ACSP.Frequency
open Module

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

def Periods (T : End k V) : Prop :=
  ∀ y, ∃ n : ℕ, (n : k) ≠ 0 ∧ (T^n) y = y

theorem has_eigen [IsAlgClosed k] {T : End k V} (per : Periods T) (x : V) (nz : x ≠ 0) :
    ∃ c : k, ∃ v : V, v ≠ 0 ∧ T v = c • v := by
  obtain ⟨n,hn,e⟩ := per x
  have pos : 0 < n := Nat.pos_of_ne_zero (fun h => hn (by rw [h,Nat.cast_zero]))
  let S := Set.range (fun i : Fin n => (T^i.val) x)
  let U := Submodule.span k S
  have mem : x ∈ U := Submodule.subset_span ⟨⟨0,pos⟩,by simp⟩
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr
    ((Submodule.ne_bot_iff _).mpr ⟨x,mem,nz⟩)
  have : FiniteDimensional k U := Module.Finite.span_of_finite k (Set.finite_range _)
  have stable : U ≤ U.comap T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change T ((T^i.val) x) ∈ U
    rw [← Module.End.mul_apply,← pow_succ']
    by_cases h : i.val+1 = n
    · rw [h,e]
      exact mem
    exact Submodule.subset_span ⟨⟨i.val+1,by omega⟩,rfl⟩
  let f : End k U := T.restrict (fun _ h => stable h)
  obtain ⟨c,hc⟩ := f.exists_eigenvalue
  obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
  exact ⟨c,v.val,fun h => hv.2 (Subtype.ext h),congrArg Subtype.val hv.apply_eq_smul⟩

theorem no_block {T : End k V} (per : Periods T) {c : k} {x y : V}
    (e : T x = c • x) (block : T y - c • y = x) : x = 0 := by
  by_contra nz
  obtain ⟨n,hn,py⟩ := per y
  have px : (T^n) x = x := by
    rw [← block,map_sub,map_smul,← Module.End.mul_apply, (Commute.pow_right (Commute.refl T) n).eq.symm,
      Module.End.mul_apply,py]
  have powers (m : ℕ) : (T^m) x = c^m • x := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',Module.End.mul_apply,ih,map_smul,e,← mul_smul,pow_succ]
  have root : c^n = 1 := by
    apply smul_left_injective k nz
    change c^n • x = (1 : k) • x
    rw [← powers,px,one_smul]
  have step (m : ℕ) :
      c • (T^m) y = c^(m+1) • y + ((m : k) * c^m) • x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',Module.End.mul_apply,← map_smul,ih,map_add,map_smul,map_smul,
        sub_eq_iff_eq_add.mp block,e,smul_add,← mul_smul,← mul_smul,
        Nat.cast_succ,add_mul,one_mul,mul_assoc,← pow_succ,← pow_succ,add_smul]
      abel
  have h := step n
  rw [py,pow_succ,root,one_mul,mul_one] at h
  exact (smul_ne_zero hn nz) (add_left_cancel ((add_zero _).trans h)).symm

/-- It is enough to know that the kernel and image of every scalar
difference contain x whenever nonzero. -/
theorem scalar [IsAlgClosed k] {T : End k V} (per : Periods T)
    (x : V) (nz : x ≠ 0)
    (kernel : ∀ c : k, ∀ v : V, v ≠ 0 → T v = c • v → T x = c • x)
    (image : ∀ c : k, ∀ v : V, T v ≠ c • v → ∃ y, T y - c • y = x) :
    ∃ c : k, ∀ v, T v = c • v := by
  obtain ⟨c,v,nv,ev⟩ := has_eigen per x nz
  refine ⟨c,fun z => ?_⟩
  by_contra h
  obtain ⟨y,block⟩ := image c z h
  exact nz (no_block per (kernel c v nv ev) block)

end ACSP.Frequency
