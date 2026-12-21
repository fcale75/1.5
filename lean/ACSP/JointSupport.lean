import ACSP.PrincipalSchur

/-! # A simultaneous eigenvector in the specified spectral support

For a locally finite commuting action, a vector surviving localization
gives a common eigenvector surviving localization. This also applies to
a tower of finite-dimensional spaces. No semisimplicity is required.
-/
namespace ACSP.Picard
open Module
noncomputable section
variable {k V Z : Type} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
    [CommRing Z] (a : Z →+* End k V) (θ : Z →+* k)

def survivesAt (x : V) : Prop := ∀ z, θ z ≠ 0 → a z x ≠ 0

def preserves (T : Set (End k V)) (W : Submodule k V) : Prop :=
  ∀ b ∈ T, ∀ x ∈ W, b x ∈ W

theorem joint_support (T : Set (End k V))
    (comm : ∀ b ∈ T, ∀ c ∈ T, ∀ y, b (c y) = c (b y))
    (incl : ∀ z, a z ∈ T)
    {U : Submodule k V} (fin : FiniteDimensional k U) (st : preserves T U)
    {v : V} (mem : v ∈ U) (good : survivesAt a θ v) :
    ∃ y ∈ U, y ≠ 0 ∧ survivesAt a θ y ∧ ∀ b ∈ T, ∃ c : k, b y = c • y := by
  classical
  let P := fun n : ℕ => ∃ W ≤ U, FiniteDimensional k W ∧ preserves T W ∧
    (∃ x ∈ W, survivesAt a θ x) ∧ finrank k W = n
  have start : ∃ n, P n := ⟨_,U,le_rfl,fin,st,⟨v,mem,good⟩,rfl⟩
  obtain ⟨W,le,fd,stable,⟨x,hx,surv⟩,size⟩ := Nat.find_spec start
  have low {L : Submodule k V} (sub : L ≤ W) (sl : preserves T L)
      (ex : ∃ y ∈ L, survivesAt a θ y) : finrank k W ≤ finrank k L :=
    size.trans_le (Nat.find_min' start
      ⟨L,sub.trans le,Submodule.finiteDimensional_of_le sub,sl,ex,rfl⟩)
  have nx : x ≠ 0 := by
    intro e
    exact surv 1 (by simp) (by rw [e,map_zero])
  have : Nontrivial W := ⟨⟨⟨x,hx⟩,0,fun e => nx (congrArg Subtype.val e)⟩⟩
  refine ⟨x,le hx,nx,surv,?_⟩
  intro b hb
  let d : End k W := b.restrict (stable b hb)
  obtain ⟨c,hc⟩ := d.exists_eigenvalue
  obtain ⟨u,hu⟩ := hc.exists_hasEigenvector
  let D : W →ₗ[k] V := (b - c • LinearMap.id).comp W.subtype
  have applyD (y : W) : D y = b y.val - c • y.val := rfl
  have sm (f) (hf : f ∈ T) (y : W) :
      D ⟨f y.val,stable f hf _ y.property⟩ = f (D y) := by
    simp only [applyD,map_sub,map_smul,comm b hb f hf]
  have range_le : D.range ≤ W := by
    rintro _ ⟨y,rfl⟩
    exact W.sub_mem (stable b hb _ y.property) (W.smul_mem _ y.property)
  have sr : preserves T D.range := by
    rintro f hf _ ⟨y,rfl⟩
    exact ⟨_,sm f hf y⟩
  have bad : ¬ survivesAt a θ (D ⟨x,hx⟩) := by
    intro ok
    have bound := low range_le sr ⟨_,⟨_,rfl⟩,ok⟩
    have h := D.finrank_range_add_finrank_ker
    have inj := LinearMap.ker_eq_bot.mp (show D.ker = ⊥ from Submodule.finrank_eq_zero.mp (by omega))
    apply hu.2
    apply inj
    rw [map_zero,applyD,sub_eq_zero]
    exact congrArg Subtype.val hu.apply_eq_smul
  unfold survivesAt at bad
  push Not at bad
  obtain ⟨z,nz,kill⟩ := bad
  let L := W ⊓ LinearMap.ker (b - c • (LinearMap.id : End k V))
  have sl : preserves T L := by
    rintro f hf y ⟨hy,ty⟩
    exact ⟨stable f hf y hy,LinearMap.mem_ker.mpr
      ((sm f hf ⟨y,hy⟩).trans ((congrArg f (show D ⟨y,hy⟩ = 0 from ty)).trans (map_zero _)))⟩
  have lm : a z x ∈ L := ⟨stable _ (incl z) x hx,
    LinearMap.mem_ker.mpr ((sm _ (incl z) ⟨x,hx⟩).trans kill)⟩
  have ok : survivesAt a θ (a z x) := by
    intro t nt
    have h := surv (t*z) (by rw [map_mul]; exact mul_ne_zero nt nz)
    rw [map_mul] at h
    exact h
  have sub : L ≤ W := inf_le_left
  have eq := Submodule.eq_of_le_of_finrank_le sub (low sub sl ⟨_,lm,ok⟩)
  have t : x ∈ L := eq.symm ▸ hx
  exact ⟨c,sub_eq_zero.mp (show b x - c • x = 0 from t.2)⟩

end
end ACSP.Picard
