import ACSP.FrameScalars
import ACSP.OddTorsion

/-! # Translations acting on products form a subgroup -/
namespace ACSP.Arithmetic.HamiltonSplit.LocalFunctions
noncomputable section
open Inversion Sp
variable {k X : Type} [Field k] [AddCommGroup X] {R : LocalFunctions k X}
    {F G : Frame k X} {c : X → kˣ}

theorem RegularChange.shifted (h : R.RegularChange F G c) (x : X) :
    R.RegularChange (move F x) (move G x) (fun y => c (y+x)) :=
  fun y => R.translate y x _ (h (y+x))

theorem move_twice (F : Frame k X) (y x : X) :
    move (move F y) x = move F (x+y) := by
  ext u v
  simp [move,add_assoc]

variable {H Z X₀ : Type} [AddCommGroup H] [Module k H] [AddCommGroup Z] [Module k Z]
    [AddCommGroup X₀] {j : OddIndex} {L : OddLevel k Z}
    (T : OddTorsion L X₀ j) (inc : X →+ X₀)
    (p : H →ₗ[k] R.sections F →ₗ[k] L.space)

def ActsOnProduct (x : X) : Prop :=
  ∃ (c : X → kˣ) (h : R.RegularChange (move F x) F c) (g : L.T),
    T.label (.ofMul (L.E.q g)) = inc x ∧
      ∀ z u, L.ρ g (p z u) = p z (translateBy h u)

variable {T inc p} {x y : X}

theorem ActsOnProduct.add (a : ActsOnProduct T inc p x) (b : ActsOnProduct T inc p y) :
    ActsOnProduct T inc p (x+y) := by
  obtain ⟨c,h,g,hg,ag⟩ := a
  obtain ⟨d,t,f,hf,af⟩ := b
  have e := t.shifted x
  rw [move_twice] at e
  refine ⟨_,e.compose h,g*f,?_,fun z u => ?_⟩
  · rw [map_mul]
    change T.label (.ofMul (L.E.q g) + .ofMul (L.E.q f)) = _
    rw [map_add,hg,hf,map_add]
  · rw [map_mul,LinearEquiv.mul_apply,af,ag]
    apply congrArg (p z)
    refine Subtype.ext (funext (fun w => ?_))
    change (c w).val * ((d (w+x)).val * u.val (w+x+y)) =
      (c w * d (w+x)).val * u.val (w+(x+y))
    rw [Units.val_mul,mul_assoc,add_assoc]

theorem ActsOnProduct.neg (a : ActsOnProduct T inc p x) :
    ActsOnProduct T inc p (-x) := by
  obtain ⟨c,h,g,hg,ag⟩ := a
  have e := h.inverse.shifted (-x)
  rw [move_twice,neg_add_cancel,move_zero] at e
  refine ⟨_,e,g⁻¹,?_,fun z u => ?_⟩
  · rw [map_inv]
    change T.label (-Additive.ofMul (L.E.q g)) = _
    rw [map_neg,hg,map_neg]
  · apply (L.ρ g).injective
    rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one,ag]
    change p z u = _
    apply congrArg (p z)
    refine Subtype.ext (funext (fun w => ?_))
    change u.val w = (c w).val * (((c (w+x + -x))⁻¹).val * u.val (w+x + -x))
    rw [add_neg_cancel_right,← mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mul]

def productSubgroup (T : OddTorsion L X₀ j) (inc : X →+ X₀)
    (p : H →ₗ[k] R.sections F →ₗ[k] L.space) : AddSubgroup X where
  carrier := {x | ActsOnProduct T inc p x}
  add_mem' := ActsOnProduct.add
  neg_mem' := ActsOnProduct.neg
  zero_mem' := by
    have h : R.RegularChange (move F 0) F 1 := by
      rw [move_zero]
      intro x
      simp only [Pi.one_apply,mul_one,div_self',Units.val_one]
      exact (R.ring x).one_mem
    refine ⟨1,h,1,by rw [map_one,show Additive.ofMul (1 : L.K) = 0 from rfl,map_zero,map_zero],fun z u => ?_⟩
    rw [map_one]
    change p z u = _
    apply congrArg (p z)
    refine Subtype.ext (funext (fun w => ?_))
    change u.val w = (1 : kˣ).val * u.val (w+0)
    rw [add_zero,Units.val_one,one_mul]

theorem ActsOnProduct.all_lifts [IsAlgClosed k] {N : Frame k X}
    [FiniteDimensional k (R.sections N)] (a : ActsOnProduct T inc p x)
    (s : R.sections N) (nz : ∃ w, s.val w ≠ 0) (h : R.RegularChange (move F x) F c) :
    ∃ g : L.T, T.label (.ofMul (L.E.q g)) = inc x ∧
      ∀ z u, L.ρ g (p z u) = p z (translateBy h u) := by
  obtain ⟨d,t,g,hg,ag⟩ := a
  obtain ⟨b,hb⟩ := translate_proportional s nz t h
  have eq : L.E.q (L.E.scalar b) = 1 := (L.E.exactness _).mpr ⟨b,rfl⟩
  refine ⟨L.E.scalar b * g,by rw [map_mul,eq,one_mul,hg],fun z u => ?_⟩
  rw [map_mul,LinearEquiv.mul_apply,L.scalar,ag,hb,map_smul]

end
end ACSP.Arithmetic.HamiltonSplit.LocalFunctions
