import ACSP.HurwitzBinaryExtension

/-! # Averaging lifts in characteristic two -/
namespace ACSP.Hurwitz.Multiplier
open Inflation
noncomputable section
variable {G E L : Type} [Group G] [Group E] [Group L] {k : Type} [Field k] [CharP k 2]

namespace Extension
variable {p : E →* G} (X : Extension p k)

variable {I : Type} [Fintype I]

/-- The affine sum of an odd number of points in a fibre. -/
def Balanced (a : I → E) (x : E) : Prop :=
  ∃ d : I → k, ∑ i, d i = 0 ∧ ∀ i, X.z (d i) * x = a i

theorem balance (odd : Odd (Fintype.card I)) (a : I → E) {g : G}
    (over : ∀ i, p (a i) = g) : ∃ x, p x = g ∧ X.Balanced a x := by
  obtain ⟨y,hy⟩ := X.sur g
  choose d hd using fun i => X.offset (hy.trans (over i).symm)
  let t := ∑ i, d i
  have card : (Fintype.card I : k) = 1 := by
    obtain ⟨m,hm⟩ := odd
    rw [hm,Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero k 2,zero_mul,zero_add,Nat.cast_one]
  refine ⟨X.z t * y,by rw [map_mul,X.proj,one_mul,hy],fun i => d i - t,?_,?_⟩
  · rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul k,card,one_smul]
    exact sub_self _
  intro i
  rw [← mul_assoc,← X.add,sub_add_cancel,hd]

theorem balance_unique (odd : Odd (Fintype.card I)) {a : I → E} {x y : E}
    (eq : p x = p y) (hx : X.Balanced a x) (hy : X.Balanced a y) : x = y := by
  obtain ⟨t,rfl⟩ := X.offset eq
  obtain ⟨d,h,d₀⟩ := hx
  obtain ⟨e,g,e₀⟩ := hy
  have step (i : I) : d i = e i + t := by
    apply X.inj
    apply mul_right_cancel (b := x)
    rw [d₀,X.add,mul_assoc,e₀]
  have card : (Fintype.card I : k) = 1 := by
    obtain ⟨m,hm⟩ := odd
    rw [hm,Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero k 2,zero_mul,zero_add,Nat.cast_one]
  simp only [step,Finset.sum_add_distrib,g,zero_add,Finset.sum_const,Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul k,card,one_smul] at h
  rw [h,X.zero,one_mul]

omit [CharP k 2] in
theorem balance_mul {a b c : I → E} {x y : E} (s : Equiv.Perm I)
    (eq : ∀ i, c i = a (s i) * b i)
    (hx : X.Balanced a x) (hy : X.Balanced b y) : X.Balanced c (x*y) := by
  obtain ⟨d,h,d₀⟩ := hx
  obtain ⟨e,g,e₀⟩ := hy
  refine ⟨fun i => d (s i) + e i,?_,?_⟩
  · rw [Finset.sum_add_distrib,Equiv.sum_comp s d,h,g,add_zero]
  intro i
  rw [X.shift,d₀,e₀,eq]

end Extension
end
end ACSP.Hurwitz.Multiplier
