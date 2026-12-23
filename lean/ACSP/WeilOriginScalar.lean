import ACSP.WeilFormulas

/-! A covariant action in any characteristic preserves the line
of evaluation at zero in the dual on the Siegel parabolic. -/
namespace ACSP.Sp.Parameter
open Matrix Weil
open scoped Matrix
noncomputable section

variable {k I P : Type} [Field k] [Field P] [TopologicalSpace P] [IsTopologicalRing P]
    [Fintype I] [DecidableEq I] {ψ : Multiplicative P →* kˣ}
    {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}
    {ω : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P} {φ : Test k I P}

theorem Covariant.origin_scalar (cov : Covariant lc ω) (nt : ∃ t, ψ (.ofAdd t) ≠ 1)
    (one : φ.val 0 = 1)
    {g : GroupSp I P} (p : Preserves g) (f : Test k I P) : (ω g f).val 0 = (ω g φ).val 0 * f.val 0 := by
  let ev : Test k I P →ₗ[k] k := (LinearMap.proj 0).comp (testFunctions _ _).subtype
  let T := (ev.comp (ω g).toLinearMap) - (ω g φ).val 0 • ev
  let W := T.ker.map (testFunctions k (I → P)).subtype
  have e (y : Test k I P) : T y = (ω g y).val 0 - (ω g φ).val 0 * y.val 0 := rfl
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
    · have z : T φ = 0 := by rw [e,one,mul_one,sub_self]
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

