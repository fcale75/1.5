import ACSP.BallCocycles

/-!
# Cohomology at a principal level

Represent a class fixed by the full principal subgroup by an invariant
cocycle. Two such cocycles define the same class precisely when their
difference is the boundary of an invariant function.
-/
namespace ACSP.Picard.Sim.Ball
noncomputable section
variable {Γ I : Type} [Group Γ] {t : ℕ} [Fact t.Prime] {τ : Γ →* GroupAt ℚ_[t] I}
    {X k : Type} [MulAction Γ X] [Field k] {q : ℕ}
local notation "G" => GroupAt ℚ_[t] I

def atLevel (τ : Γ →* G) (X k : Type) [MulAction Γ X] [Field k] (q : ℕ) :
    Submodule k (cycles τ X k) where
  carrier := {c | ∀ a ∈ fullLevel t I q, onCycles τ X k a c = c}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy a ha := by rw [map_add,hx a ha,hy a ha]
  smul_mem' r _ hx a ha := by rw [map_smul,hx a ha]

theorem right (c : atLevel τ X k q) (γ : Γ) (x : X) (g a : G) (ha : a ∈ fullLevel t I q) :
    c.val.val.val (γ,x) (g*a) = c.val.val.val (γ,x) g :=
  congrArg (fun z : cycles τ X k => z.val.val (γ,x) g) (c.property a ha)

theorem cocycle (c : atLevel τ X k q) (γ δ : Γ) (x : X) (g : G) :
    c.val.val.val (γ*δ,x) g = c.val.val.val (γ,δ • x) (τ δ * g) + c.val.val.val (δ,x) g :=
  c.val.property γ δ x g

variable (M : Model τ X k)

theorem image_fixed (c : atLevel τ X k q) (g : G) (hg : Deep q g) :
    M.ρ g (M.p c.val) = M.p c.val := by
  rw [M.equiv,c.property g (mem_full.mpr hg)]

def toClass (q : ℕ) : atLevel τ X k q →ₗ[k] fullFixed q M.ρ where
  toFun c := ⟨⟨M.p c.val,by
    intro g hg
    apply image_fixed M c
    refine ⟨⟨0,?_⟩,hg.2⟩
    rw [hg.1]
    simp⟩,image_fixed M c⟩
  map_add' x y := Subtype.ext (Subtype.ext (M.p.map_add _ _))
  map_smul' r x := Subtype.ext (Subtype.ext (M.p.map_smul _ _))

set_option maxHeartbeats 600000 in
theorem onto_class (tk : (t:k) ≠ 0) (q : ℕ) : Function.Surjective (toClass M q) := by
  intro v
  obtain ⟨c,hc⟩ := M.onto v.val.val
  have fix (g : G) (hg : g ∈ fullLevel t I q) : M.p (onCycles τ X k g c) = M.p c := by
    rw [← M.equiv,hc]
    exact v.property _ (mem_full.mp hg)
  obtain ⟨z,hz,stable⟩ := lift_full (V := ↥(cycles τ X k)) (W := M.V)
    (ρ := onCycles τ X k) tk q (cycles_smooth τ X k) M.p c fix
  exact ⟨⟨z,stable⟩,Subtype.ext (Subtype.ext (hz.trans hc))⟩

theorem zero_class (tk : (t:k) ≠ 0) (c : atLevel τ X k q) :
    toClass M q c = 0 ↔ ∃ f : functions X G k, boundary τ X k f = c.val ∧
      ∀ g ∈ fullLevel t I q, shift X G k g f = f := by
  constructor
  · intro zero
    have h : M.p c.val = 0 := congrArg (fun v : fullFixed q M.ρ => v.val.val) zero
    obtain ⟨f,hf⟩ := (M.zero _).mp h
    have fix (g : G) (hg : g ∈ fullLevel t I q) :
        boundary τ X k (shift X G k g f) = boundary τ X k f := by
      rw [boundary_shift,hf,c.property _ hg]
    obtain ⟨a,ha,stable⟩ := lift_full (V := ↥(functions X G k))
      (W := ↥(cycles τ X k)) (ρ := shift X G k) tk q (shift_smooth X) (boundary τ X k) f fix
    exact ⟨a,ha.trans hf,stable⟩
  rintro ⟨f,hf,_⟩
  exact Subtype.ext (Subtype.ext ((M.zero _).mpr ⟨f,hf⟩))

end
end ACSP.Picard.Sim.Ball

