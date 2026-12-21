import ACSP.HerbrandAction

/-! # Joining two families and making the choices equivariant -/
namespace ACSP.Herbrand
noncomputable section
open MulAction
variable {G X X' Y Y' : Type} [Group G] [MulAction G X] [MulAction G X']

@[instance_reducible] def sumAction (G X X' : Type) [Group G] [MulAction G X] [MulAction G X'] :
    MulAction G (X ⊕ X') where
  smul a := Sum.map (a • ·) (a • ·)
  one_smul := by
    rintro (x|x)
    · exact congrArg Sum.inl (one_smul G x)
    exact congrArg Sum.inr (one_smul G x)
  mul_smul := by
    rintro g h (x|x)
    · exact congrArg Sum.inl (mul_smul g h x)
    exact congrArg Sum.inr (mul_smul g h x)

attribute [local instance] sumAction

theorem Fibers.join {q : X → Y} {q' : X' → Y'} {e : Y → ℕ} {e' : Y' → ℕ}
    (h : Fibers G q e) (h' : Fibers G q' e') :
    Fibers G (Sum.map q q') (Sum.elim e e') := by
  constructor
  · rintro (y|y)
    · obtain ⟨x,rfl⟩ := h.onto y
      exact ⟨Sum.inl x,rfl⟩
    obtain ⟨x,rfl⟩ := h'.onto y
    exact ⟨Sum.inr x,rfl⟩
  · have a (g : G) (x : X) : g • (Sum.inl x : X ⊕ X') = Sum.inl (g • x) := rfl
    have b (g : G) (x : X') : g • (Sum.inr x : X ⊕ X') = Sum.inr (g • x) := rfl
    rintro (x|x) (y|y) <;> simp [a,b,h.orbit,h'.orbit]
  rintro (x|x)
  · have eq : stabilizer G (Sum.inl x : X ⊕ X') = stabilizer G x := by
      ext g
      exact Sum.inl.injEq _ _ |>.to_iff
    rw [eq]
    exact h.size x
  have eq : stabilizer G (Sum.inr x : X ⊕ X') = stabilizer G x := by
    ext g
    exact Sum.inr.injEq _ _ |>.to_iff
  rw [eq]
  exact h'.size x

variable {A : Type} [CommGroup A] [Fintype G]

def symmetrize (f : G → A →* A) (u : X → A) (x : X) : A :=
  ∏ g, f g (u (g⁻¹ • x))

theorem symmetrize_action (f : G → A →* A) (mul : ∀ g h x, f g (f h x) = f (g*h) x)
    (u : X → A) (g : G) (x : X) :
    f g (symmetrize f u x) = symmetrize f u (g • x) := by
  rw [symmetrize,map_prod,symmetrize]
  apply Fintype.prod_equiv (Equiv.mulLeft g)
  intro a
  change _ = f (g*a) (u ((g*a)⁻¹ • g • x))
  rw [mul_inv_rev,mul_smul,inv_smul_smul,mul]

end
end ACSP.Herbrand
