import ACSP.BallRestriction

/-!
# The action on the component through the base point

A rational element γ representing the translation h carries the base
point to its translate. Compare the cocycle identity for xγ and γy,
where x and y belong to the stabilizer and xγ = γy.
-/
namespace ACSP.Picard.Sim.Ball
noncomputable section
variable {Γ I : Type} [Group Γ] {t : ℕ} [Fact t.Prime] {τ : Γ →* GroupAt ℚ_[t] I}
    {X k : Type} [MulAction Γ X] [Field k] {q : ℕ}
local notation "G" => GroupAt ℚ_[t] I

section
variable {C V Z : Type} [AddCommMonoid C] [Module k C] [AddCommGroup V] [Module k V]
    [AddCommGroup Z] [Module k Z]

theorem descend (p : C →ₗ[k] V) (r : C →ₗ[k] Z) (onto : Function.Surjective p)
    (kill : ∀ c, p c = 0 → r c = 0) : ∃ f : V →ₗ[k] Z, ∀ c, f (p c) = r c := by
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  refine ⟨r.comp s,fun c => ?_⟩
  have h : p (s (p c)) = p c := LinearMap.congr_fun hs _
  have eq := kill (s (p c) + (-1:k) • c) (by rw [map_add,h,map_smul,neg_one_smul,add_neg_cancel])
  rw [map_add,map_smul,neg_one_smul,← sub_eq_add_neg,sub_eq_zero] at eq
  exact eq

theorem split_map (r : V →ₗ[k] Z) (onto : Function.Surjective r) :
    ∃ e : V ≃ₗ[k] Z × r.ker, ∀ v, (e v).1 = r v := by
  obtain ⟨s,hs⟩ := r.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have id (z) : r (s z) = z := LinearMap.congr_fun hs z
  let a := (LinearMap.id : V →ₗ[k] V) - s.comp r
  have mem (v : V) : a v ∈ r.ker := by
    change r (v - s (r v)) = 0
    rw [map_sub,id,sub_self]
  let f := r.prod (a.codRestrict r.ker mem)
  have inv (z : Z) (w : r.ker) : f (s z + w.val) = (z,w) := by
    have eq : r (s z + w.val) = z := by rw [map_add,id,LinearMap.mem_ker.mp w.property,add_zero]
    refine Prod.ext eq (Subtype.ext ?_)
    change s z + w.val - s (r (s z + w.val)) = w.val
    rw [eq,add_sub_cancel_left]
  have inj : Function.Injective f := by
    have left (v : V) : s (f v).1 + (f v).2.val = v := add_sub_cancel _ _
    intro v w eq
    exact (left v).symm.trans (by rw [eq,left])
  exact ⟨LinearEquiv.ofBijective f ⟨inj,fun w => ⟨_,inv w.1 w.2⟩⟩,fun _ => rfl⟩

end

variable {L : Type} [Group L] (b : BasePoint τ X L q)

def translateLevel (h : J t I q) (c : atLevel τ X k q) : atLevel τ X k q := by
  let z := inclusion t I q h
  refine ⟨onCycles τ X k z c.val,fun g hg => ?_⟩
  have deep := mem_full.mp hg
  have level : Deep q (z⁻¹ * g * z) :=
    ⟨by simpa [z,inclusion] using deep.1,
      (normal_next h ((1,g.2) : G) ⟨rfl,deep.2⟩).2⟩
  have e := c.property _ (mem_full.mpr level)
  let μ := onCycles τ X k
  calc
    _ = μ z (μ (z⁻¹ * g * z) c.val) := by
      change μ g (μ z c.val) = _
      rw [← LinearEquiv.mul_apply,← map_mul,← LinearEquiv.mul_apply,← map_mul,
        ← mul_assoc z,mul_inv_cancel_left]
    _ = _ := congrArg (μ z) e

theorem translate_class (M : Model τ X k) (h : J t I q) (c : atLevel τ X k q) :
    toClass M q (translateLevel h c) =
      ⟨act q M.ρ h (toClass M q c).val,full_stable q M.ρ h _ (toClass M q c).property⟩ :=
  Subtype.ext (Subtype.ext (M.equiv (inclusion t I q h) c.val).symm)

theorem BasePoint.translation (c : atLevel τ X k q) (h : J t I q) (γ : Γ)
    (away : γ • b.x = b.x) (here : (inclusion t I q h)⁻¹ * τ γ ∈ fullLevel t I q)
    (x y : L) (conj : b.u x * γ = γ * b.u y) :
    b.evaluate k c (.ofMul y) = b.evaluate k (translateLevel h c) (.ofMul x) := by
  let z := inclusion t I q h
  have eq := cocycle c (b.u x) γ b.x 1
  rw [conj,cocycle,away,(b.fixes y).1,mul_one,mul_one] at eq
  have left := right c γ b.x 1 _ (b.fixes y).2
  rw [one_mul] at left
  have rep := right c (b.u x) b.x z _ here
  rw [show z * ((inclusion t I q h)⁻¹ * τ γ) = τ γ from mul_inv_cancel_left _ _] at rep
  rw [left,rep,add_comm] at eq
  change c.val.val.val (b.u y,b.x) 1 = c.val.val.val (b.u x,b.x) (1*z)
  rw [one_mul]
  exact add_right_cancel eq

end
end ACSP.Picard.Sim.Ball

