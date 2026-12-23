import ACSP.HurwitzEdgePaths

/-! # Flat permutation labels detect homotopy of edge paths -/
namespace ACSP.Hurwitz.Complex
noncomputable section
variable {V : Type} {E : V → V → Prop} {p q r z : V}

open scoped Classical
variable (T : ∀ p, Paths E p z ≃ Paths E z z) (rev : ∀ {x y}, E x y → E y x)

def transport (p q : V) : Equiv.Perm (Paths E z z) :=
  if h : E p q then ((T q).symm.trans (crossEdge h (rev h))).trans (T p) else 1

theorem transport_apply (h : E p q) (a : Paths E q z) :
    transport T rev p q (T q a) = T p (prepend h a) := by
  simp [transport,h,crossEdge]

theorem transport_flat : Flat E (transport T rev) := by
  constructor
  · intro p q h
    apply eq_inv_of_mul_eq_one_left
    ext a
    obtain ⟨b,rfl⟩ := (T q).surjective a
    rw [Equiv.Perm.mul_apply,transport_apply T rev h,
      transport_apply T rev (rev h),prepend_cancel]
    rfl
  · intro p q r h g l
    ext a
    obtain ⟨b,rfl⟩ := (T r).surjective a
    rw [Equiv.Perm.mul_apply,transport_apply T rev g,transport_apply T rev h,
      transport_apply T rev l,prepend_triangle h g l]

variable (F : V → Equiv.Perm (Paths E z z))

include rev in
theorem transport_constant
    (eq : ∀ x y, E x y → transport T rev x y = (F x)⁻¹ * F y)
    (a : EdgePath E p z) :
    F p (T p (pathClass a)) = F z (T z (pathClass (.nil z))) := by
  induction a with
  | nil x => rfl
  | @step p q z h b ih =>
    change F p (T p (prepend h (pathClass b))) = _
    rw [← transport_apply T rev h,eq p q h,Equiv.Perm.mul_apply,
      ← Equiv.Perm.mul_apply (F p),mul_inv_cancel,Equiv.Perm.one_apply]
    exact ih T F eq

theorem contract_paths (con : Connected E) (rev : ∀ {x y}, E x y → E y x)
    (flat : Trivializes E (Equiv.Perm (Paths E z z))) (a b : EdgePath E p z) :
    Deform E a b := by
  let T := fun x => (fiber_equiv con rev z x).some
  obtain ⟨F,eq⟩ := flat _ (transport_flat T rev)
  have h := (transport_constant T rev F eq a).trans (transport_constant T rev F eq b).symm
  exact Quotient.exact ((T p).injective ((F p).injective h))

end
end ACSP.Hurwitz.Complex
