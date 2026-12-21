import ACSP.SubgroupTest

/-!
# Restriction to a rational conjugate of one fixed subgroup

For the quaternionic coordinate subgroup in Proposition 4.1(1) translate
the character instead of varying the target of the restriction map.
The arbitrary prescribed open subgroup can impose conditions at all
places in a finite set S.
-/
namespace ACSP.Detection
open Kernel Topology
open scoped commutatorElement
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous

variable {Γ E A F B k : Type*} [Group Γ] [Group E] [Group F] [Group A] [Group B]
    [TopologicalSpace E] [TopologicalSpace F] [IsTopologicalGroup E] [IsTopologicalGroup F]
    [Field k] {p : E →* A} {q : F →* B} {φ : F →* E} {ψ : B →* A}

def restrictV (k : Type*) [Field k] (cont : Continuous φ) (square : ∀ a, p (φ a) = ψ (q a)) :
    V p.ker k →ₗ[k] V q.ker k where
  toFun f := restriction f cont (maps_kernel square)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem restriction_action (cont : Continuous φ) (square : ∀ a, p (φ a) = ψ (q a))
    (g : F) (f : V p.ker k) :
    restrictV k cont square (onV E p.ker k (φ g) f) =
      onV F q.ker k g (restrictV k cont square f) := by
  apply Subtype.ext
  funext c
  change f.val (conjugate (φ g)⁻¹ (⟨φ c.val,maps_kernel square c.property⟩ : p.ker)) =
    f.val ⟨φ (conjugate g⁻¹ c).val,maps_kernel square (conjugate g⁻¹ c).property⟩
  apply congrArg f.val
  apply Subtype.ext
  change (φ g)⁻¹ * φ c.val * (φ g)⁻¹⁻¹ = φ (g⁻¹*c.val*g⁻¹⁻¹)
  rw [map_mul,map_mul,map_inv,map_inv,map_inv]

def restrictX (k : Type*) [Field k] (cont : Continuous φ) (square : ∀ a, p (φ a) = ψ (q a)) :
    X E p.ker k →ₗ[k] X F q.ker k :=
  (invariants E p.ker k).mapQ _ (restrictV k cont square) (by
    intro f h g
    rw [← restriction_action,h (φ g)])

theorem restrictX_apply (cont : Continuous φ) (square : ∀ a, p (φ a) = ψ (q a)) (f : V p.ker k) :
    restrictX k cont square ((invariants E p.ker k).mkQ f) =
      (invariants F q.ker k).mkQ (restriction f cont (maps_kernel square)) := rfl

/-- Conjugate by b in the large group. -/
def transport {D : Type*} [Group D] (a : E) (ι : D →* E) : D →* E :=
  (MulAut.conj a).toMonoidHom.comp ι

omit [TopologicalSpace E] [TopologicalSpace F] [IsTopologicalGroup E] [IsTopologicalGroup F] in
theorem square_conj (square : ∀ a, p (φ a) = ψ (q a)) (b : E) (a : F) :
    p (transport b φ a) = transport (p b) ψ (q a) := by
  change p (b*φ a*b⁻¹) = p b * ψ (q a) * (p b)⁻¹
  rw [map_mul,map_mul,map_inv,square]

omit [IsTopologicalGroup F] in
theorem cont_conj (cont : Continuous φ) (b : E) : Continuous (transport b φ) :=
  (continuous_const.mul cont).mul continuous_const

omit [IsTopologicalGroup F] in
theorem translate (cont : Continuous φ) (square : ∀ a, p (φ a) = ψ (q a))
    (f : V p.ker k) (b : E) :
    restrictV k cont square (onV E p.ker k b⁻¹ f) =
      restriction f (cont_conj cont b) (maps_kernel (square_conj square b)) := by
  apply Subtype.ext
  funext c
  change (onV E p.ker k b⁻¹ f).val ⟨φ c.val,maps_kernel square c.property⟩ = _
  rw [onV_apply,inv_inv]
  rfl

variable [TopologicalSpace A] {j : Γ →* E} {L : Type*} [Group L]

/-- The geometric conditions still needed for a coordinate subgroup.
They refer to elements, local components and rational changes of basis
only. The open set O can require a direction of approach to the axis. -/
def Geometry (j : Γ →* E) (p : E →* A) (q : F →* B) (φ : F →* E) (ψ : B →* A)
    (v : Factor L B) (s t : E) (D : OpenSubgroup A) (K : Subgroup A) : Prop :=
  ∀ U ∈ 𝓝 (p t), ∀ m : ℕ, 0 < m → ∃ O : Set A, IsOpen O ∧ (1 : A) ∈ closure O ∧
    ∀ γ : Γ, p (j γ) ∈ O → ∃ (β : Γ) (a : F), p (j β) ∈ D ∧
      transport (j β) φ a = ⁅j γ,s⁆ ∧
      (∃ h : L, transport (p (j β)) ψ (v.incl h) ∈ U) ∧
      (∃ r : L, r^m = v.proj (q a) ∧ transport (p (j β)) ψ (v.incl r) ∈ K)

variable {W H : Subgroup A} [W.Normal] [H.Normal] [Group.IsPerfect W]
    [Group.IsPerfect H] [IsSimpleGroup (W ⧸ Subgroup.center W)]

/-- Proposition 4.1(1) reduced to the geometric input above. -/
theorem coordinate [TotallyDisconnectedSpace E] [Group.IsPerfect L]
    (dense : DenseRange j) (proper : IsProperMap p)
    (op : IsOpenMap p) (onto : Function.Surjective p)
    (centralW : Centrality p.ker p W) (centralH : Centrality p.ker p H)
    (s : E) (sW : W) (nc : sW ∉ Subgroup.center W)
    (conj : ∀ w : W, p s * w.val = (sW*w*sW⁻¹).val * p s)
    (t : E) (h : H) (proj : p t = h.val) (comm : Commute (p t) (p s))
    (generate : Subgroup.closure (contracted h) = ⊤)
    (K : Subgroup A) (cp : IsCompact (K : Set A))
    (D : OpenSubgroup A) (away : (W : Set A) ⊆ D)
    (cont : Continuous φ) (square : ∀ a, p (φ a) = ψ (q a))
    (smallOnto : Function.Surjective q) (v : Factor L B)
    (geo : Geometry j p q φ ψ v s t D K)
    (x : X E p.ker k) (nz : x ≠ 0) :
    ∃ η : Γ, p (j η) ∈ D ∧ restrictX k cont square (onX E p.ker k (j η) x) ≠ 0 := by
  obtain ⟨f,rfl⟩ := (invariants E p.ker k).mkQ_surjective x
  obtain ⟨δ,hδ,U,hU,Z,m,hm,test,approx⟩ := prepare dense proper op onto centralW centralH
    s sW nc conj t h proj comm generate K cp D.isOpen away f nz
  obtain ⟨O,hO,acc,span⟩ := geo U hU m hm
  obtain ⟨γ,hγ,z⟩ := approx O hO acc
  obtain ⟨β,a,hβ,e,near,root⟩ := span γ hγ
  have det := detects test (cont_conj cont (j β)) _ (square_conj square (j β))
    smallOnto v a (by rw [e]; exact z) near root
  refine ⟨β⁻¹*δ,?_,?_⟩
  · rw [map_mul,map_inv,map_mul,map_inv]
    exact D.mul_mem (D.inv_mem hβ) hδ
  · rw [map_mul j,map_inv j,map_mul,LinearEquiv.mul_apply,onX_apply,onX_apply]
    change (invariants F q.ker k).mkQ (restrictV k cont square
      (onV E p.ker k (j β)⁻¹ (onV E p.ker k (j δ) f))) ≠ 0
    rw [translate]
    exact det

end ACSP.Detection
