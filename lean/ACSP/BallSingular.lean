import ACSP.CosetComponents

/-!
# An injection from principal invariants to ordinary singular H¹

A torsion-free level gives a covering space whose components are
indexed by pairs of cosets. This argument applies equally to noncompact
quotients. No comparison of Hecke eigenvalues enters the injection.
-/
namespace ACSP.Picard.Sim.Ball
open Singular
noncomputable section
variable {Γ I : Type} [Group Γ] {t : ℕ} [Fact t.Prime] {τ : Γ →* GroupAt ℚ_[t] I}
    {X k : Type} [MulAction Γ X] [Field k] {q : ℕ}
local notation "G" => GroupAt ℚ_[t] I
open Labels
theorem descend_injection {A B C : Type} [AddCommMonoid A] [AddCommGroup B] [AddCommGroup C]
    [Module k A] [Module k B] [Module k C] (p : A →ₗ[k] B) (r : A →ₗ[k] C)
    (onto : Function.Surjective p) (eq : ∀ x, r x = 0 ↔ p x = 0) :
    ∃ j : B →ₗ[k] C, Function.Injective j ∧ ∀ x, j (p x) = r x := by
  obtain ⟨j,hj⟩ := descend p r onto (fun c => (eq c).mpr)
  refine ⟨j,(injective_iff_map_eq_zero j).mpr ?_,hj⟩
  intro x hx
  obtain ⟨y,rfl⟩ := onto x
  exact (eq y).mp ((hj y).symm.trans hx)

variable [Finite I] (M : Model τ X k) (tk : (t : k) ≠ 0)

include tk in
theorem exact_iff (c : atLevel τ X k q) :
    exactAction (fromLevel c) ↔ toClass M q c = 0 := by
  rw [zero_class M tk]
  constructor
  · rintro ⟨f,hf⟩
    let v (x : X) (g : G) := f (atPoint τ q x g)
    have fix (a : G) (ha : a ∈ fullLevel t I q) : translate X G k a v = v := by
      funext x g
      exact congrArg (fun y => f ⟨x,y⟩) (QuotientGroup.mk_mul_of_mem g ha)
    have sm : v ∈ functions X G k :=
      smooth_of_fixed (μ := translate X G k) (v := v) (U := fullLevel t I q) (full_open q) fix
    refine ⟨⟨v,sm⟩,?_,fun a ha => Subtype.ext (fix a ha)⟩
    apply Subtype.ext
    apply Subtype.ext
    funext p g
    exact (hf p.1 (atPoint τ q p.2 g)).symm.trans (fromLevel_point c p.1 p.2 g)
  rintro ⟨u,hu,h⟩
  have fixed (x : X) (g a : G) (ha : a ∈ fullLevel t I q) : u.val x (g*a) = u.val x g :=
    congrArg (fun z : functions X G k => z.val x g) (h _ ha)
  choose f hf using fun x => descend_function _ (fixed x)
  refine ⟨fun b => f b.away b.localCoset,?_⟩
  intro γ b
  obtain ⟨x,g,rfl⟩ := every b
  change (fromLevel c).val γ (atPoint τ q x g) =
    f (γ • x) (QuotientGroup.mk (τ γ*g)) - f x (QuotientGroup.mk g)
  rw [fromLevel_point,hf,hf,← hu]
  rfl

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] [MulAction Γ E]
    (D : Components Γ E Y (Labels τ X q))

def singularClass (D : Components Γ E Y (Labels τ X q)) (k : Type) [Field k] :
    atLevel τ X k q →ₗ[k] H1 Y k :=
  (D.classOf k).comp (readLevel τ X k q)

set_option maxHeartbeats 500000 in
include tk in
theorem comparison :
    ∃ j : fullFixed q M.ρ →ₗ[k] H1 Y k, Function.Injective j ∧
      ∀ c, j (toClass M q c) = singularClass D k c := by
  have zero (c : atLevel τ X k q) : singularClass D k c = 0 ↔ toClass M q c = 0 := by
    change D.classOf k (fromLevel c) = 0 ↔ _
    rw [D.class_zero,exact_iff M tk]
  exact descend_injection (A := ↥(atLevel τ X k q)) (B := ↥(fullFixed q M.ρ))
    (C := H1 Y k) (k := k) (toClass M q) (singularClass D k) (onto_class M tk q) zero

end
end ACSP.Picard.Sim.Ball
