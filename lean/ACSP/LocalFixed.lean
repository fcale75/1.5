import ACSP.CharacterSpace
import Mathlib.Tactic.Group

/-!
# Local fixed vectors in the quotient by global invariants

The centrality result after inverting a place is isolated as a criterion
on closed normal subgroups of C. Its application to a character and the
passage to the quotient by invariant characters are proved here.
-/
namespace ACSP.Kernel

variable {C E A k : Type*} [Group C] [TopologicalSpace C] [Group E] [Group A]
    [MulDistribMulAction E C] [ContinuousConstSMul E C] [Field k]
    {p : E →* A} {H : Subgroup A}

/-- The closed normal subgroup killed by every translate of the character. -/
def orbitKernel (E : Type*) [Group E] [MulDistribMulAction E C] (f : V C k) : Subgroup C where
  carrier := {x | ∀ g : E, f.val (g • x) = 0}
  one_mem' := fun g => by rw [smul_one,at_one]
  mul_mem' := by
    intro x y hx hy g
    rw [smul_mul', f.property.1,hx g,hy g,add_zero]
  inv_mem' := by
    intro x hx g
    rw [smul_inv',at_inv,hx g,neg_zero]

omit [ContinuousConstSMul E C] in
theorem orbit_normal (f : V C k) : (orbitKernel E f).Normal := by
  constructor
  intro x hx a g
  rw [smul_mul',smul_mul',smul_inv',at_conj]
  exact hx g

theorem orbit_closed (f : V C k) : IsClosed (orbitKernel E f : Set C) := by
  have eq : (orbitKernel E f : Set C) = ⋂ g : E, {x | f.val (g • x) = 0} := by
    ext x
    rw [Set.mem_iInter]
    rfl
  rw [eq]
  exact isClosed_iInter fun g =>
    (f.property.2.comp_continuous (continuous_const_smul g)).isClosed_fiber 0

omit [ContinuousConstSMul E C] in
theorem orbit_stable (f : V C k) (a : E) (x : C) (hx : x ∈ orbitKernel E f) :
    a • x ∈ orbitKernel E f := by
  intro g
  rw [← mul_smul]
  exact hx (g*a)

/-- The application of the centrality theorem in Proposition 3.1.
H is the local factor, p the projection from the arithmetic completion.
The premise expresses centralization of C/N by every lift of H. -/
def Centrality (C : Type*) [Group C] [TopologicalSpace C] [MulDistribMulAction E C]
    (p : E →* A) (H : Subgroup A) : Prop :=
  ∀ N : Subgroup C, N.Normal → IsClosed (N : Set C) →
    (∀ a : E, ∀ x ∈ N, a • x ∈ N) →
    (∀ a : E, p a ∈ H → ∀ x : C, (a • x)*x⁻¹ ∈ N) →
    ∀ a : E, ∀ x : C, (a • x)*x⁻¹ ∈ N

theorem globally_fixed [H.Normal] (criterion : Centrality C p H) (f : V C k)
    (fixed : ∀ a : E, p a ∈ H → ∀ x : C, f.val (a • x) = f.val x) :
    f ∈ invariants E C k := by
  have local_comm (a : E) (ha : p a ∈ H) (x : C) : (a • x)*x⁻¹ ∈ orbitKernel E f := by
    intro b
    have conj : p (b*a*b⁻¹) ∈ H := by
      rw [map_mul,map_mul,map_inv]
      exact Subgroup.Normal.conj_mem inferInstance _ ha _
    have same := fixed _ conj (b • x)
    rw [mul_smul,inv_smul_smul,mul_smul] at same
    rw [smul_mul',smul_inv',f.property.1,at_inv,same,add_neg_cancel]
  have full := criterion _ (orbit_normal f) (orbit_closed f) (orbit_stable f) local_comm
  intro g
  apply Subtype.ext
  funext x
  have eq : f.val ((1 : E) • ((g⁻¹ • x)*x⁻¹)) = 0 := full g⁻¹ x 1
  rw [one_smul,f.property.1,at_inv,← sub_eq_add_neg,sub_eq_zero] at eq
  exact eq

noncomputable def adelicV (k : Type*) [Field k] (onto : Function.Surjective p)
    (inner : Inner C p) : A →* V C k ≃ₗ[k] V C k :=
  p.liftOfSurjective onto ⟨_,kernel_onV inner k⟩

theorem adelicV_apply (k : Type*) [Field k] (onto : Function.Surjective p)
    (inner : Inner C p) (g : E) : adelicV k onto inner (p g) = onV E C k g :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨_,kernel_onV inner k⟩ _

/-- Perfectness of the local group kills the homomorphism of differences.
The local group need not lift homomorphically to E. -/
theorem fixed_lift [Group.IsPerfect H] (onto : Function.Surjective p)
    (inner : Inner C p) (f : V C k)
    (fix : ∀ a : H, adelic k onto inner a.val ((invariants E C k).mkQ f) =
      (invariants E C k).mkQ f) : ∀ a : H, adelicV k onto inner a.val f = f := by
  let ρ := adelicV k onto inner
  have diff (a : H) : ρ a.val f - f ∈ invariants E C k := by
    have h := fix a
    obtain ⟨g,hg⟩ := onto a.val
    unfold ρ
    rw [← hg,adelicV_apply]
    rw [← hg,adelic_apply,onX_apply] at h
    exact (Submodule.Quotient.eq _).mp h
  have inv (a b : H) : ρ a.val (ρ b.val f - f) = ρ b.val f - f := by
    obtain ⟨g,hg⟩ := onto a.val
    have eq : ρ a.val = onV E C k g := by rw [← hg]; exact adelicV_apply _ _ _ _
    rw [eq]
    exact diff b g
  let d : H →* Multiplicative (V C k) := {
    toFun a := .ofAdd (ρ a.val f - f)
    map_one' := by simp
    map_mul' := by
      intro a b
      have eq := inv a b
      rw [map_sub] at eq
      rw [Subgroup.coe_mul,map_mul,LinearEquiv.mul_apply,← ofAdd_add,← eq]
      congr 1
      abel }
  intro a
  have zero : d a = 1 :=
    Abelianization.commutator_subset_ker d Group.IsPerfect.mem_commutator
  exact sub_eq_zero.mp (Multiplicative.ofAdd.injective zero)

/-- There are no local fixed vectors in X. -/
theorem no_local_fixed [H.Normal] [Group.IsPerfect H] (onto : Function.Surjective p)
    (inner : Inner C p) (criterion : Centrality C p H) (x : X E C k)
    (hx : ∀ a : H, adelic k onto inner a.val x = x) : x = 0 := by
  obtain ⟨f,rfl⟩ := (invariants E C k).mkQ_surjective x
  have lift := fixed_lift onto inner f hx
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply globally_fixed criterion
  intro g hg c
  have e := lift ⟨p g⁻¹,by rw [map_inv]; exact H.inv_mem hg⟩
  change adelicV k onto inner (p g⁻¹) f = f at e
  rw [adelicV_apply] at e
  have atC := congrArg (fun v : V C k => v.val c) e
  simpa only [onV_apply,inv_inv] using atC

end ACSP.Kernel
