import ACSP.Isolate
import ACSP.Nonconstant

/-!
# Obtaining a single ball by translating on the perpendicular

The original vector x gives an H-valued restriction on T. A difference
of two values is nonzero. Acting on this difference by the perpendicular
group and then subtracting a shear gives a nonzero vector whose
coordinates avoid frequency zero. Each translate on the perpendicular
applies a single linear map to all values of the original restriction.
-/
namespace ACSP.Balls
open Projection Sp.Line
noncomputable section
variable {T G k V H : Type} [Group T] [Group G] [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup H] [Module k H]
    {τ : T →* V ≃ₗ[k] V} {σ : G →* V ≃ₗ[k] V} {ρ : G →* H ≃ₗ[k] H}
    {res : V →ₗ[k] H} {x z : V} {t u : T}

def orbit (σ : G →* V ≃ₗ[k] V) (x : V) := Submodule.span k (Set.range (fun g => σ g x))

theorem along_orbit (comm : ∀ t g, Commute (τ t) (σ g))
    (eq : ∀ g y, res (σ g y) = ρ g (res y)) (hz : z ∈ orbit σ x) :
    ∃ L : H →ₗ[k] H, ∀ t, restriction τ res z t = L (restriction τ res x t) := by
  induction hz using Submodule.span_induction with
  | mem z h =>
    obtain ⟨g,rfl⟩ := h
    refine ⟨(ρ g).toLinearMap,fun t => ?_⟩
    change res (τ t (σ g x)) = ρ g (res (τ t x))
    rw [← LinearEquiv.mul_apply,(comm t g).eq,LinearEquiv.mul_apply,eq]
  | zero => exact ⟨0,by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨L,hl⟩ := ha
    obtain ⟨M,hm⟩ := hb
    exact ⟨L+M,fun t => by rw [map_add,Pi.add_apply,hl,hm,LinearMap.add_apply]⟩
  | smul a b _ hb =>
    obtain ⟨L,hl⟩ := hb
    exact ⟨a • L,fun t => by rw [map_smul,Pi.smul_apply,hl,LinearMap.smul_apply]⟩

def diff (τ : T →* V ≃ₗ[k] V) (res : V →ₗ[k] H) (t u : T) :=
  res.comp (τ t).toLinearMap - res.comp (τ u).toLinearMap

variable {X C : Type} [TopologicalSpace X] [Finite C]

theorem single [Group.IsPerfect G] [IsSimpleGroup (G ⧸ Subgroup.center G)]
    (comm : ∀ t g, Commute (τ t) (σ g))
    (eq : ∀ g y, res (σ g y) = ρ g (res y))
    (fixed : ∀ v, (∀ g, ρ g v = v) → v = 0)
    (ne : restriction τ res x t ≠ restriction τ res x u)
    (ev : V →ₗ[k] X → k) (inj : Function.Injective ev)
    (label : X → C) (lc : IsLocallyConstant label)
    (cp : ∀ v, IsCompact (Function.support (ev v)))
    (h : G) (nc : h ∉ Subgroup.center G)
    (sep : ∀ v, ∀ p ∈ Function.support (ev (σ h v - v)),
      ∀ q ∈ Function.support (ev (σ h v - v)), label p ≠ label q →
        ∃ f, Acts ((orbit σ x).map ev) f ∧ f p ≠ f q) :
    ∃ c : C, ∃ z ∈ orbit σ x, diff τ res t u z ≠ 0 ∧
      ∀ p, label p ≠ c → ev z p = 0 := by
  let r := diff τ res t u
  have nz : r x ≠ 0 := sub_ne_zero.mpr ne
  have equiv (g : G) (y : V) : r (σ g y) = ρ g (r y) := by
    change res (τ t (σ g y)) - res (τ u (σ g y)) = ρ g (res (τ t y) - res (τ u y))
    rw [← LinearEquiv.mul_apply,(comm t g).eq,LinearEquiv.mul_apply,eq,
      ← LinearEquiv.mul_apply (τ u),(comm u g).eq,LinearEquiv.mul_apply,eq,map_sub]
  obtain ⟨g,moved⟩ := Detection.moved ρ (ρ h) h nc
    (fun g => by rw [← map_mul,← map_mul,inv_mul_cancel_right]) fixed _ nz
  have seen : r (σ h (σ g x) - σ g x) ≠ 0 := by
    rw [map_sub,equiv,equiv]
    exact sub_ne_zero.mpr moved
  have mem : σ h (σ g x) - σ g x ∈ orbit σ x :=
    (orbit σ x).sub_mem (Submodule.subset_span ⟨h*g,by simp⟩) (Submodule.subset_span ⟨g,rfl⟩)
  exact isolate ev inj label lc (orbit σ x) r mem seen (cp _) (sep (σ g x))

section Relations
variable {S Y : Type} [Group S] [AddCommGroup Y] [Module k Y]
    {i : S →* T} {ω : S →* Y ≃ₗ[k] Y} {ball : Y}

def satisfies (π : S →* V ≃ₗ[k] V) (x : V) (ω : S →* Y ≃ₗ[k] Y) (ball : Y) : Prop :=
  ∀ (s : Finset S) (a : S → k), (∑ g ∈ s, a g • ω g ball) = 0 → (∑ g ∈ s, a g • π g x) = 0

theorem coefficient (comm : ∀ t g, Commute (τ t) (σ g))
    (eq : ∀ g y, res (σ g y) = ρ g (res y))
    (hz : z ∈ orbit σ x) (seen : diff τ res t u z ≠ 0)
    (rel : satisfies (τ.comp i) z ω ball) :
    ∃ f : H →ₗ[k] k, (f ∘ restriction τ res x) ∈ relations i ω ball ∧
      Varies (f ∘ restriction τ res x) := by
  obtain ⟨L,hL⟩ := along_orbit comm eq hz
  obtain ⟨l,nz⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff k _).mp seen)
  refine ⟨l.comp L,?_,t,u,?_⟩
  · intro s a h r
    have zero := congrArg (fun y => l (res (τ r y))) (rel s a h)
    simp only [map_sum,map_smul,smul_eq_mul,MonoidHom.comp_apply,map_zero] at zero
    simp only [Function.comp_apply,LinearMap.comp_apply,← hL]
    simp only [← restriction_right]
    exact zero
  · change l (L (restriction τ res x t)) ≠ l (L (restriction τ res x u))
    rw [← hL,← hL]
    apply sub_ne_zero.mp
    rw [← map_sub]
    exact nz

variable {I B : Type} [AddCommGroup B] [Module k B]

theorem inherit_relations (π : S →* V ≃ₗ[k] V) (comm : ∀ g h, Commute (π g) (σ h))
    (p : I → V →ₗ[k] B) (inj : ∀ v, (∀ j, p j v = 0) → v = 0)
    (stable : ∀ j v, p j v = 0 → ∀ g, p j (π g v) = 0)
    (other : ∀ j v, p j v = 0 → ∀ g, p j (σ g v) = 0)
    (hz : z ∈ orbit σ x)
    (rel : ∀ j, p j z ≠ 0 → ∀ (s : Finset S) (a : S → k),
      (∑ g ∈ s, a g • ω g ball) = 0 → p j (∑ g ∈ s, a g • π g x) = 0) :
    satisfies π z ω ball := by
  intro s a zero
  apply inj
  intro j
  by_cases h : p j z = 0
  · simp only [map_sum,map_smul,stable j z h,smul_zero,Finset.sum_const_zero]
  have eq := rel j h s a zero
  clear h
  let A : V →ₗ[k] V := ∑ g ∈ s, a g • (π g).toLinearMap
  have act (v : V) : A v = ∑ g ∈ s, a g • π g v := by simp [A,LinearMap.sum_apply]
  rw [← act]
  refine (show orbit σ x ≤ (p j ∘ₗ A).ker from ?_) hz
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  change p j (A (σ g x)) = 0
  have move (l : S) : π l (σ g x) = σ g (π l x) := by
    rw [← LinearEquiv.mul_apply,(comm l g).eq,LinearEquiv.mul_apply]
  rw [act]
  simp_rw [move,← map_smul (σ g),← map_sum (σ g)]
  exact other j _ eq g

end Relations

end
end ACSP.Balls
