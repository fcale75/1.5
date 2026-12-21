import ACSP.WeilOrigin

/-!
# Evaluation at zero on the Siegel parabolic

For any element preserving the modulation subspace, the difference
of evaluation at zero before and after its action is invariant under
modulations. Its kernel contains the even vector with value one at
zero, and the differences of all functions with their modulations.
These span the full space.
-/
namespace ACSP.Sp.Parameter
open Matrix Weil
open scoped Matrix
noncomputable section

variable {k I P : Type} [Field k] [Field P] [TopologicalSpace P] [IsTopologicalRing P]
    [Fintype I] [DecidableEq I] {ψ : Multiplicative P →* kˣ}
    {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}
    {ω : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P} {φ : Test k I P}

def Preserves (g : GroupSp I P) : Prop :=
  ∀ b : I → P, ∃ a : I → P, act g (Sum.elim b 0) = Sum.elim a 0

theorem modulation (lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a)))
    (nt : ∃ t, ψ (.ofAdd t) ≠ 1) {x y : I → P} (ne : x ≠ y) :
    ∃ (m : (I → P) → k) (a : I → P),
      IsLocallyConstant m ∧ m x ≠ m y ∧ m 0 = 1 ∧
      ∀ f, (op lc (Sum.elim a 0) f).val = m * f.val := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp ne
  obtain ⟨t,ht⟩ := nt
  let u : I → P := Pi.single i (t / (x i - y i))
  have dif : u ⬝ᵥ x - u ⬝ᵥ y = t := by
    rw [← dotProduct_sub,single_dotProduct,Pi.sub_apply,div_mul_cancel₀ _ (sub_ne_zero.mpr h)]
  refine ⟨fun z => (ψ (.ofAdd (u ⬝ᵥ z)) : k),u,
    (lc.comp Units.val).comp_continuous (continuous_const.dotProduct continuous_id),
    ?_,by simp,?_⟩
  · intro eq
    have e : ψ (.ofAdd (u ⬝ᵥ x)) = ψ (.ofAdd (u ⬝ᵥ y)) := Units.ext eq
    apply ht
    rw [← dif,sub_eq_add_neg,ofAdd_add,ofAdd_neg,map_mul,map_inv,e,mul_inv_cancel]
  intro f
  funext z
  simp only [op,apply_pair,smul_zero,sub_zero,zero_add,Pi.mul_apply]

variable [CharP k 2] [CharZero P]

theorem Covariant.parabolic (cov : Covariant lc ω) (nt : ∃ t, ψ (.ofAdd t) ≠ 1)
    (one : φ.val 0 = 1) (even : ∀ x, φ.val (-x) = φ.val x)
    {g : GroupSp I P} (p : Preserves g) (f : Test k I P) : (ω g f).val 0 = f.val 0 := by
  let ev : Test k I P →ₗ[k] k := (LinearMap.proj 0).comp (testFunctions _ _).subtype
  let T := (ev.comp (ω g).toLinearMap) - ev
  let W := T.ker.map (testFunctions k (I → P)).subtype
  have e (y : Test k I P) : T y = (ω g y).val 0 - y.val 0 := rfl
  have stable (a : I → P) (z : Test k I P) : T (op lc (Sum.elim a 0) z) = T z := by
    obtain ⟨b,hb⟩ := p a
    unfold op
    rw [e,e,← LinearEquiv.mul_apply,cov,hb,LinearEquiv.mul_apply]
    simp [apply_pair]
  have sep : ∀ x y, x ≠ y → ∃ m, Projection.Acts W m ∧ m x ≠ m y := by
    intro x y ne
    obtain ⟨m,a,h,ne,_,v⟩ := modulation lc nt ne
    refine ⟨m,⟨h,?_⟩,ne⟩
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,LinearMap.mem_ker.mpr ((stable a z).trans hz),v z⟩
  have mem : f.val ∈ W := by
    apply Theta.patch sep f.property.1 f.property.2
    intro x hx
    by_cases h : x = 0
    · have z : T φ = 0 := sub_eq_zero.mpr (cov.origin nt one even g φ even)
      exact ⟨φ.val,⟨φ,z,rfl⟩,φ.property.1,φ.property.2,by rw [h,one]; exact one_ne_zero⟩
    obtain ⟨m,a,_,ne,h0,v⟩ := modulation lc nt h
    let b := op lc (Sum.elim a 0) f - f
    have z : T b = 0 := by unfold b; rw [map_sub,stable,sub_self]
    refine ⟨b.val,⟨b,z,rfl⟩,b.property.1,b.property.2,?_⟩
    change (op lc (Sum.elim a 0) f).val x - f.val x ≠ 0
    rw [v,Pi.mul_apply]
    apply sub_ne_zero.mpr
    exact fun eq => ne (mul_right_cancel₀ hx (eq.trans (by rw [h0,one_mul])))
  obtain ⟨y,hy,eq⟩ := mem
  have m : T f = 0 := (show y = f from Subtype.ext eq) ▸ LinearMap.mem_ker.mp hy
  exact sub_eq_zero.mp m

end
end ACSP.Sp.Parameter
