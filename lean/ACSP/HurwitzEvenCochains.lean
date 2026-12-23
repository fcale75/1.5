import ACSP.HurwitzConjugateDefect

/-! # The two exact sequences on the coordinate planes

A cocycle with values in S comes from an even vector. Its class
is measured by the value of that vector at zero. For a two-cocycle
with values in S, take a primitive d in all functions, then apply
the same argument to the symmetrization of d.
-/
namespace ACSP.Hurwitz.Inflation
open ProductCohomology Module
noncomputable section

variable {G L P F k : Type} [Group G] [Group L] [Group P] [Field F] [Field k]

variable [CharP k 2] (ρ : L →* Functions F k ≃ₗ[k] Functions F k)
    (norm : ∀ g v, symmetrize F k (ρ g v) = ρ g (symmetrize F k v))
local notation "N" => symmetrize F k

def NoAdd (L k : Type) [Group L] [Field k] : Prop :=
  ∀ f : L → k, (∀ x y, f (x*y) = f x + f y) → ∀ x, f x = 0

include norm in
theorem even_primitive (free : NoFixed ρ) (one : FirstZero ρ)
    (f : L → Functions F k) (h : One ρ f) (mem : ∀ g, f g ∈ S F k) :
    ∃ v, (N) v = 0 ∧ ∀ g, f g = diff ρ g v := by
  obtain ⟨v,hv⟩ := one f h
  refine ⟨v,free _ ?_,hv⟩
  intro g
  have e := (norm_zero _).mpr (mem g).2
  rw [hv,diff,map_sub,norm,sub_eq_zero] at e
  exact e

include norm in
theorem evaluation_generator (free : NoFixed ρ) (one : FirstZero ρ)
    (f : L → Functions F k) (h : One ρ f) (mem : ∀ g, f g ∈ S F k) :
    ∃ a : k, ∃ w ∈ S F k, ∀ g,
      f g = a • diff ρ g (delta F k) + diff ρ g w := by
  obtain ⟨v,even,hv⟩ := even_primitive ρ norm free one f h mem
  refine ⟨v 0,v - v 0 • delta F k,⟨?_,(norm_zero _).mp ?_⟩,?_⟩
  · simp [delta_zero]
  · rw [map_sub,map_smul,even,delta_even,smul_zero,sub_self]
  intro g
  rw [hv]
  simp only [diff,map_sub,map_smul,smul_sub]
  abel

omit [CharP k 2] in
theorem evaluation_unique (free : NoFixed ρ) (a : k) (w : Functions F k)
    (hw : w ∈ S F k) (h : ∀ g, a • diff ρ g (delta F k) = diff ρ g w) : a = 0 := by
  have z : a • delta F k - w = 0 := by
    apply free
    intro g
    have e := h g
    rw [diff,diff,smul_sub] at e
    rw [map_sub,map_smul]
    rw [sub_eq_sub_iff_add_eq_add] at e ⊢
    exact e.trans (add_comm _ _)
  have u := congrFun (sub_eq_zero.mp z) 0
  rwa [Pi.smul_apply,delta_zero,smul_eq_mul,mul_one,hw.1] at u

include norm in
theorem primitive_norm (free : NoFixed ρ) (one : FirstZero ρ)
    (d : L → Functions F k) (mem : ∀ g h, boundary ρ d g h ∈ S F k) :
    ∃ v, (N) v = 0 ∧ ∀ g, (N) (d g) = diff ρ g v := by
  apply even_primitive ρ norm free one (fun g => (N) (d g))
  · intro g h
    have e := (norm_zero _).mpr (mem g h).2
    rw [boundary,map_sub,map_add,norm,sub_eq_zero] at e
    exact e.symm
  intro g
  exact ⟨by simp [symmetrize,CharTwo.add_self_eq_zero],
    fun x => by simp [symmetrize,add_comm]⟩

include norm in
theorem adjust_primitive [Fintype F] (two : (2 : F) ≠ 0) (odd : NoAdd L k)
    (origin : ∀ g v, (N) v = 0 → ρ g v 0 = v 0)
    (d : L → Functions F k) (mem : ∀ g h, boundary ρ d g h ∈ S F k)
    (v : Functions F k) (even : (N) v = 0) (zero : v 0 = 0)
    (hv : ∀ g, (N) (d g) = diff ρ g v) :
    ∃ c : L → Functions F k, (∀ g, c g ∈ S F k) ∧
      ∀ g h, boundary ρ d g h = boundary ρ c g h := by
  have range : v ∈ (N).range := by rw [range_S two]; exact ⟨zero,(norm_zero _).mp even⟩
  obtain ⟨u,rfl⟩ := range
  let c (g : L) := d g - diff ρ g u
  have ec (g : L) : (N) (c g) = 0 := by
    unfold c
    rw [map_sub,hv,diff,diff,map_sub,norm,sub_self]
  have eq (g h : L) : boundary ρ d g h = boundary ρ c g h := by
    simp only [boundary,c,diff,map_sub,map_mul,LinearEquiv.mul_apply]
    abel
  refine ⟨c,?_,eq⟩
  intro g
  refine ⟨odd (fun x => c x 0) ?_ g,(norm_zero _).mp (ec g)⟩
  intro x y
  have e := (mem x y).1
  rw [eq,boundary,Pi.sub_apply,Pi.add_apply,origin x _ (ec y),sub_eq_zero] at e
  exact e.symm

end
end ACSP.Hurwitz.Inflation
