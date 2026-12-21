import ACSP.BallInvariants
import ACSP.OrbitCocycle

/-!
# Restriction to one orbit at a finite level

Here L is the stabilizer of the point (x,1) in the product of
the cosets away from t with the cosets at t. Restriction is onto
and vanishes on coboundaries, also after passage to the tower.
-/
namespace ACSP.Picard.Sim.Ball
noncomputable section
variable {Γ I : Type} [Group Γ] {t : ℕ} [Fact t.Prime] {τ : Γ →* GroupAt ℚ_[t] I}
    {X k : Type} [MulAction Γ X] [Field k] {q : ℕ}
local notation "G" => GroupAt ℚ_[t] I

structure BasePoint (τ : Γ →* G) (X L : Type) [MulAction Γ X] [Group L] (q : ℕ) where
  x : X
  u : L →* Γ
  inj : Function.Injective u
  stab : ∀ γ, γ ∈ u.range ↔ γ • x = x ∧ τ γ ∈ fullLevel t I q

namespace BasePoint
variable {L : Type} [Group L] (b : BasePoint τ X L q)

theorem fixes (l : L) : b.u l • b.x = b.x ∧ τ (b.u l) ∈ fullLevel t I q :=
  (b.stab _).mp ⟨l,rfl⟩

def evaluate (k : Type) [Field k] : atLevel τ X k q →ₗ[k] (Additive L →+ k) where
  toFun c := AddMonoidHom.mk' (fun a => c.val.val.val (b.u a.toMul,b.x) 1) (by
    intro a d
    change c.val.val.val (b.u (a.toMul*d.toMul),b.x) 1 = _
    rw [map_mul,cocycle,(b.fixes d.toMul).1,mul_one]
    have e := right c (b.u a.toMul) b.x 1 _ (b.fixes d.toMul).2
    rw [one_mul] at e
    rw [e])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evaluate_zero (M : Model τ X k) (tk : (t:k) ≠ 0) (c : atLevel τ X k q)
    (zero : toClass M q c = 0) : b.evaluate k c = 0 := by
  obtain ⟨f,hf,fix⟩ := (zero_class M tk c).mp zero
  apply AddMonoidHom.ext
  intro a
  let γ := b.u a.toMul
  change c.val.val.val (γ,b.x) 1 = 0
  rw [← hf]
  change f.val (γ • b.x) (τ γ * 1) - f.val b.x 1 = 0
  have e : f.val b.x (1 * τ γ) = f.val b.x 1 :=
    congrArg (fun z : functions X G k => z.val b.x 1) (fix _ (b.fixes a.toMul).2)
  rw [one_mul] at e
  rw [mul_one,show γ • b.x = b.x from (b.fixes a.toMul).1,e,sub_self]

theorem onto_evaluate [Finite I] : Function.Surjective (b.evaluate k) := by
  intro χ
  let D := fullLevel t I q
  let _ : MulAction Γ (G ⧸ D) := MulAction.compHom _ τ
  let y₀ := (b.x,(QuotientGroup.mk 1 : G ⧸ D))
  have stab (γ : Γ) : γ • y₀ = y₀ ↔ γ ∈ b.u.range := by
    rw [b.stab]
    change (γ • b.x,(QuotientGroup.mk (τ γ * 1) : G ⧸ D)) = (b.x,QuotientGroup.mk 1) ↔ _
    rw [Prod.mk.injEq,mul_one,eq_comm (a := QuotientGroup.mk (τ γ)),QuotientGroup.eq,
      inv_one,one_mul]
  obtain ⟨c,hc,hχ,_⟩ := extend_orbit y₀ b.u b.inj stab χ
  let z (p : Γ × X) (g : G) := c p.1 (p.2,QuotientGroup.mk g)
  have eq (a : G) (ha : a ∈ D) : translate (Γ × X) G k a z = z := by
    funext p g
    exact congrArg (fun y => c p.1 (p.2,y)) (QuotientGroup.mk_mul_of_mem g ha)
  have sm : z ∈ functions (Γ × X) G k :=
    smooth_of_fixed (μ := translate (Γ × X) G k) (v := z) (U := D) (full_open q) eq
  let w : cycles τ X k := ⟨⟨z,sm⟩,fun γ δ x g => hc γ δ (x,QuotientGroup.mk g)⟩
  refine ⟨⟨w,fun a ha => Subtype.ext (Subtype.ext (eq a ha))⟩,?_⟩
  exact AddMonoidHom.ext fun l => hχ l.toMul

end BasePoint

end
end ACSP.Picard.Sim.Ball

