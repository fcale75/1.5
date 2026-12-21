import ACSP.PrincipalAveraging
import ACSP.SmoothDetection

/-!
# A model for degree one of the tower of ball quotients

Let Γ act on X (the cosets away from t) and on G (the group at t)
through τ by left multiplication. A cocycle records the value along
the arrow from (x,g) to (γx,τ(γ)g). We require a single open subgroup
of G to fix the whole function under right translation. This is the
union over finite levels, for ordinary cohomology.
-/
namespace ACSP.Picard.Sim.Ball
open Frequency
noncomputable section
variable {Γ G : Type} [Group Γ] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]

def translate (A G k : Type) [Group G] [Field k] :
    G →* (A → G → k) ≃ₗ[k] (A → G → k) where
  toFun g := {
    toFun f a h := f a (h*g)
    invFun f a h := f a (h*g⁻¹)
    left_inv f := by ext a h; simp
    right_inv f := by ext a h; simp
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  map_one' := by ext f a h; simp
  map_mul' _ _ := by ext f a h; simp [mul_assoc]

abbrev functions (A G k : Type) [Group G] [TopologicalSpace G] [Field k] :=
  smoothPart (k := k) (V := A → G → k) (translate A G k)

def shift (A G k : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field k] :
    G →* (functions A G k) ≃ₗ[k] (functions A G k) :=
  Shear.restrict (k := k) (V := A → G → k) (translate A G k) (functions A G k)
    (smooth_stable (k := k) (V := A → G → k) (translate A G k))

theorem shift_smooth {k : Type} [Field k] (A : Type) : Smooth (shift A G k) := by
  intro f
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp f.property g] with h eq
  exact Subtype.ext eq

variable (τ : Γ →* G) (X k : Type) [MulAction Γ X] [Field k]

def cycles : Submodule k (functions (Γ × X) G k) where
  carrier := {f | ∀ γ δ x g,
    f.val (γ*δ,x) g = f.val (γ,δ • x) (τ δ * g) + f.val (δ,x) g}
  zero_mem' := by intros γ δ x g; exact (zero_add (0:k)).symm
  add_mem' := by
    intro f h hf hh γ δ x g
    change f.val _ _ + h.val _ _ = (f.val _ _ + h.val _ _) + (f.val _ _ + h.val _ _)
    rw [hf,hh,add_add_add_comm]
  smul_mem' := by
    intro c f hf γ δ x g
    change c • f.val _ _ = c • f.val _ _ + c • f.val _ _
    rw [hf,smul_add]

theorem cycles_stable (a : G) (f : functions (Γ × X) G k) (hf : f ∈ cycles τ X k) :
    shift _ G k a f ∈ cycles τ X k := by
  intro γ δ x g
  change f.val (γ*δ,x) (g*a) = f.val (γ,δ • x) (τ δ * g * a) + f.val (δ,x) (g*a)
  rw [mul_assoc,hf]

def onCycles : G →* (cycles τ X k) ≃ₗ[k] (cycles τ X k) :=
  Shear.restrict (shift _ G k) _ (cycles_stable τ X k)

theorem cycles_smooth : Smooth (V := ↥(cycles τ X k)) (k := k) (onCycles τ X k) := by
  intro c
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [(shift_smooth _ c.val).eventually_eq g] with h eq
  exact Subtype.ext eq

def diff (f : X → G → k) (p : Γ × X) (g : G) : k :=
  f (p.1 • p.2) (τ p.1 * g) - f p.2 g

omit [IsTopologicalGroup G] in
theorem diff_smooth (f : functions X G k) : diff τ X k f.val ∈ functions (Γ × X) G k := by
  have e : (fun a => translate _ G k a (diff τ X k f.val)) =
      (diff τ X k) ∘ (fun a => translate _ G k a f.val) := by
    funext a p g
    change f.val _ (_ * (g*a)) - _ = f.val _ (_ * g * a) - _
    rw [mul_assoc]
    rfl
  change IsLocallyConstant _
  rw [e]
  exact IsLocallyConstant.comp f.property _

def boundary : functions X G k →ₗ[k] cycles τ X k where
  toFun f := ⟨⟨_,diff_smooth τ X k f⟩,by
    intro γ δ x g
    change diff τ X k _ _ _ = diff τ X k _ _ _ + diff τ X k _ _ _
    simp only [diff,mul_smul,map_mul,mul_assoc,sub_add_sub_cancel]⟩
  map_add' f h := by
    apply Subtype.ext
    apply Subtype.ext
    funext p g
    change diff τ X k (f.val + h.val) p g = diff τ X k _ p g + diff τ X k _ p g
    simp only [diff,Pi.add_apply]
    abel
  map_smul' c f := by
    apply Subtype.ext
    apply Subtype.ext
    funext p g
    change diff τ X k (c • f.val) p g = c • diff τ X k _ p g
    simp [diff,mul_sub]

theorem boundary_shift (a : G) (f : functions X G k) :
    boundary τ X k (shift X G k a f) = onCycles τ X k a (boundary τ X k f) := by
  apply Subtype.ext
  apply Subtype.ext
  funext p g
  change f.val (p.1 • p.2) (τ p.1 * g * a) - f.val p.2 (g*a) =
    f.val (p.1 • p.2) (τ p.1 * (g*a)) - f.val p.2 (g*a)
  rw [mul_assoc]

/-- A quotient by the coboundaries with its induced action. -/
structure QuotientModel {G k C Z : Type} [Group G] [Field k]
    [AddCommGroup C] [Module k C] [AddCommGroup Z] [Module k Z]
    (μ : G →* Z ≃ₗ[k] Z) (d : C →ₗ[k] Z) where
  V : Type
  [add : AddCommGroup V]
  [coeff : Module k V]
  ρ : G →* V ≃ₗ[k] V
  p : Z →ₗ[k] V
  onto : Function.Surjective p
  zero : ∀ z, p z = 0 ↔ ∃ f, d f = z
  equiv : ∀ g z, ρ g (p z) = p (μ g z)

attribute [instance] QuotientModel.add QuotientModel.coeff

def quotientModel {G k C Z : Type} [Group G] [Field k]
    [AddCommGroup C] [Module k C] [AddCommGroup Z] [Module k Z]
    (μ : G →* Z ≃ₗ[k] Z) (d : C →ₗ[k] Z)
    (stable : ∀ g z, z ∈ d.range → μ g z ∈ d.range) : QuotientModel μ d where
  V := Z ⧸ d.range
  ρ := onClasses μ d.range stable
  p := d.range.mkQ
  onto := d.range.mkQ_surjective
  zero _ := Submodule.Quotient.mk_eq_zero _
  equiv _ _ := rfl

abbrev Model := QuotientModel (C := ↥(functions X G k)) (Z := ↥(cycles τ X k)) (k := k)
  (onCycles τ X k) (boundary τ X k)

def tower : Model τ X k :=
  quotientModel (C := ↥(functions X G k)) (Z := ↥(cycles τ X k)) (k := k)
    (onCycles τ X k) (boundary τ X k) (by
      rintro g _ ⟨f,rfl⟩
      exact ⟨_,boundary_shift τ X k g f⟩)

theorem action_smooth (M : Model τ X k) : Smooth M.ρ := by
  intro x
  obtain ⟨c,rfl⟩ := M.onto x
  simp_rw [M.equiv]
  exact IsLocallyConstant.comp (cycles_smooth τ X k c) M.p

end
end ACSP.Picard.Sim.Ball

