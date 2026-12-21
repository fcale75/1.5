import ACSP.Restriction

/-!
# Restriction after removing two components

A rational translate may be chosen small at the selected split place
and the division place. Remove both components on the right, so that
the translated vector stays unchanged. The translating operator then
commutes with both local actions.
-/
namespace ACSP.Detection
open Kernel Topology
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous

variable {G L R k V H : Type*} [Group G] [Group L] [Group R]
    [Field k] [AddCommGroup V] [Module k V] [AddCommGroup H] [Module k H]

theorem Factor.normal (D : Factor L G) : D.incl.range.Normal := by
  constructor
  rintro _ ⟨x,rfl⟩ g
  let h := D.incl (D.proj g)
  have zero : D.proj (h⁻¹*g) = 1 := by rw [map_mul,map_inv,D.left,inv_mul_cancel]
  have e := (D.apart x _ zero).eq
  refine ⟨D.proj g * x * (D.proj g)⁻¹,?_⟩
  rw [map_mul,map_mul,map_inv]
  change h * D.incl x * h⁻¹ = _
  rw [← mul_one (h * D.incl x * h⁻¹),← mul_inv_cancel g,← mul_assoc,
    mul_assoc (h * D.incl x),mul_assoc h,e,← mul_assoc,← mul_assoc h,mul_inv_cancel,one_mul]

variable [TopologicalSpace G]

def componentFix (ρ : G →* V ≃ₗ[k] V) (sm : ∀ x, IsLocallyConstant (fun g => ρ g x))
    (f : G →* G) (cont : Continuous f) (x : V) : OpenSubgroup G where
  carrier := {g | ρ (f g) x = x}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change ρ (f (a*b)) x = x
    rw [map_mul,map_mul,LinearEquiv.mul_apply,show ρ (f b) x = x from hb]
    exact ha
  inv_mem' := by
    intro a ha
    change ρ (f a⁻¹) x = x
    apply (ρ (f a)).injective
    rw [← LinearEquiv.mul_apply,← map_mul,← map_mul,mul_inv_cancel,map_one,map_one]
    exact Eq.symm ha
  isOpen' := ((sm x).comp_continuous cont).isOpen_fiber x

theorem remove_two (ρ : G →* V ≃ₗ[k] V) (sm : ∀ x, IsLocallyConstant (fun g => ρ g x))
    (D : Factor L G) (F : Factor R G)
    (cd : Continuous (D.incl.comp D.proj)) (cf : Continuous (F.incl.comp F.proj))
    (df : ∀ r, D.proj (F.incl r) = 1) (fd : ∀ l, F.proj (D.incl l) = 1)
    (res : V →ₗ[k] H) (x : V)
    (test : ∀ U : OpenSubgroup G, (∀ g, D.proj g = 1 → F.proj g = 1 → g ∈ U) →
      ∃ g ∈ U, res (ρ g x) ≠ 0) :
    ∃ b : G, (∀ h, Commute b (D.incl h)) ∧ (∀ h, Commute b (F.incl h)) ∧ res (ρ b x) ≠ 0 := by
  let U := componentFix ρ sm _ cd x
  let W := componentFix ρ sm _ cf x
  obtain ⟨g,hg,nz⟩ := test (U ⊓ W) (by
    intro g hg hf
    change ρ (D.incl (D.proj g)) x = x ∧ ρ (F.incl (F.proj g)) x = x
    simp [hg,hf])
  let b := g * (D.incl (D.proj g))⁻¹ * (F.incl (F.proj g))⁻¹
  have bd : D.proj b = 1 := by
    unfold b
    rw [map_mul,map_mul,map_inv,map_inv,D.left,df,inv_one,mul_one,mul_inv_cancel]
  have bf : F.proj b = 1 := by
    unfold b
    rw [map_mul,map_mul,map_inv,map_inv,F.left,fd,inv_one,mul_one,mul_inv_cancel]
  refine ⟨b,fun h => (D.apart h b bd).symm,fun h => (F.apart h b bf).symm,?_⟩
  have d : ρ ((D.incl (D.proj g))⁻¹) x = x := by
    simpa only [map_inv] using (show ρ (D.incl (D.proj g⁻¹)) x = x from U.inv_mem hg.1)
  have f : ρ ((F.incl (F.proj g))⁻¹) x = x := by
    simpa only [map_inv] using (show ρ (F.incl (F.proj g⁻¹)) x = x from W.inv_mem hg.2)
  unfold b
  rw [map_mul,map_mul,LinearEquiv.mul_apply,LinearEquiv.mul_apply,f,d]
  exact nz

variable {E B A : Type*} [Group E] [Group B] [Group A]
    [TopologicalSpace E] [IsTopologicalGroup E] [TopologicalSpace B] [IsTopologicalGroup B]
    {p : E →* G} {q : B →* A} {φ : B →* E} {η : A →* G}

omit [TopologicalSpace G] in
theorem Factor.no_fixed (D : Factor L G) [Group.IsPerfect L]
    (onto : Function.Surjective p) (cent : Centrality p.ker p D.incl.range)
    (x : X E p.ker k) (fix : ∀ h, adelic k onto (ker_inner p) (D.incl h) x = x) : x = 0 := by
  have := D.normal
  have := Group.IsPerfect.range D.incl
  apply no_local_fixed onto (ker_inner p) cent x
  rintro ⟨_,h,rfl⟩
  exact fix h

omit [TopologicalSpace G] in
theorem rational_fixed (onto : Function.Surjective p) (cont : Continuous φ)
    (square : ∀ b, p (φ b) = η (q b)) (δ : E)
    (comm : ∀ b, Commute δ (φ b)) (x : X E p.ker k) :
    restrictX k cont square (adelic k onto (ker_inner p) (p δ) x) =
      restrictX k cont square x := by
  obtain ⟨f,rfl⟩ := (invariants E p.ker k).mkQ_surjective x
  rw [adelic_apply,onX_apply,restrictX_apply,restrictX_apply]
  apply congrArg (invariants B q.ker k).mkQ
  apply Subtype.ext
  funext b
  change f.val (conjugate δ⁻¹ (⟨φ b.val,maps_kernel square b.property⟩ : p.ker)) =
    f.val ⟨φ b.val,maps_kernel square b.property⟩
  apply congrArg f.val
  apply Subtype.ext
  change δ⁻¹ * φ b.val * δ⁻¹⁻¹ = φ b.val
  rw [inv_inv,mul_assoc,← (comm b.val).eq,inv_mul_cancel_left]

end ACSP.Detection
