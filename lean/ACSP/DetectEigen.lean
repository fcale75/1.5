import ACSP.Frequency

/-!
# Detecting the average by evaluations near a point

Each translate of v has a prescribed constant value on some
neighbourhood. The neighbourhood may depend on the translate.
Averaging over the finite quotient preserves a nonzero value.
-/
namespace ACSP.Frequency
open Filter
noncomputable section
variable {k V G X : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]

theorem detect_eigen (ρ : G →* V ≃ₗ[k] V) (χ : G →* kˣ)
    {L : Type} [Group L] [Finite L] (π : G →* L) (surj : Function.Surjective π)
    (unit : (Nat.card L : k) ≠ 0) (factor : ∀ a b, π a = π b → ρ a = ρ b)
    (l : Filter X) [l.NeBot] (test : X → V →ₗ[k] k)
    (v : V) (c : k) (nz : c ≠ 0)
    (ev : ∀ g, ∀ᶠ x in l, test x (ρ g v) = (χ g : k) * c) :
    ∃ w : V, w ≠ 0 ∧ Eigen ρ χ w := by
  classical
  let _ := Fintype.ofFinite L
  rw [Nat.card_eq_fintype_card] at unit
  have fin : FiniteOrbit ρ χ v := by
    refine ⟨L,inferInstance,inferInstance,π,surj,unit,?_⟩
    intro a b e
    obtain ⟨x,ha,hb⟩ := ((ev a).and (ev b)).exists
    rw [factor a b e,hb] at ha
    have h : χ b = χ a := Units.ext (mul_right_cancel₀ nz ha)
    rw [twist,twist,h,factor a b e]
  let Z : Submodule k V := {
    carrier := {u | ∀ᶠ x in l, test x u = 0}
    zero_mem' := Eventually.of_forall fun x => map_zero _
    add_mem' := fun {u w} hu hw => (hu.and hw).mono fun x e => by rw [map_add,e.1,e.2,zero_add]
    smul_mem' := fun a u hu => hu.mono fun x e => by rw [map_smul,e,smul_zero] }
  have base : ∀ᶠ x in l, test x v = c := by simpa using ev 1
  obtain ⟨w,eig,keep⟩ := average ρ χ fin
  have good : w - v ∈ Z := by
    apply keep
    intro g
    change ∀ᶠ x in l, test x (twist ρ χ g v - v) = 0
    filter_upwards [ev g,base] with x e b
    rw [map_sub,b,twist,map_smul,e,smul_eq_mul,← mul_assoc,Units.inv_mul,one_mul,sub_self]
  refine ⟨w,?_,eig⟩
  intro zero
  obtain ⟨x,h,b⟩ := ((show ∀ᶠ x in l, test x (w-v) = 0 from good).and base).exists
  rw [zero,map_sub,map_zero,b,zero_sub,neg_eq_zero] at h
  exact nz h

end
end ACSP.Frequency
