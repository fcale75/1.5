import ACSP.SphericalFunctional

/-! # The vector valued Hecke sum in coordinates on the residue projective line -/
namespace ACSP.ClassSet.Neighbor
open Matrix SplitCoordinates Weil
noncomputable section
variable {P κ A : Type} [Field P] [Field κ] {O : Subring P}
    [Group A] [TopologicalSpace A] {U : Subgroup A} (q : HeckePlace U)
    (r : O →+* κ) {π : Pˣ} (int : π.val ∈ O)
    (red : ∀ x : O, π.inv * x.val ∈ O ↔ r x = 0)
    (i : GL (Fin 2) P →* A) (level : ∀ g, i g ∈ U ↔ integralGL O g)
    (direction : q.element = i (dilation π))
    (full : ∀ u : U, ∃ g, q.v.incl (q.v.proj u.val) = i g)

include int red level direction full in
theorem lines (b : κ → O) (hb : ∀ t, r (b t) = t) :
    ∃ e : Option κ ≃ Set.range q.coset, ∀ t,
      (e t).val = QuotientGroup.mk (i (rep b t * dilation π)) := by
  let f : Option κ → Set.range q.coset := fun t =>
    Set.rangeFactorization q.coset ⟨i (rep b t),(level _).mpr (integral b t)⟩
  have bij : Function.Bijective f := by
    apply (Function.bijective_iff_existsUnique _).mpr
    rintro ⟨_,u,rfl⟩
    obtain ⟨g,hg⟩ := full u
    have hu := q.level _ u.property
    rw [hg,level] at hu
    have eq (t : Option κ) : f t = ⟨q.coset u,⟨u,rfl⟩⟩ ↔
        integralGL O ((dilation π)⁻¹ * ((rep b t)⁻¹*g) * dilation π) := by
      rw [← Subtype.val_inj]
      change QuotientGroup.mk (i (rep b t) * q.element) = q.coset u ↔ _
      rw [← q.localRep_coset,HeckePlace.localRep,hg,direction,QuotientGroup.eq,← level]
      simp only [map_mul,map_inv,_root_.mul_inv_rev,mul_assoc]
    simp_rw [eq]
    exact unique r int red b hb hu
  refine ⟨Equiv.ofBijective f bij,fun t => ?_⟩
  change QuotientGroup.mk (i (rep b t) * q.element) = _
  rw [direction,map_mul]

variable [IsTopologicalGroup A] {k X : Type} [Field k] [AddCommGroup X] [Module k X]
    {σ : A →* X ≃ₗ[k] X}

omit [TopologicalSpace A] [IsTopologicalGroup A] in
theorem on_cosets {x : X} (hx : x ∈ fixedSpace σ U) {g h : A}
    (eq : g⁻¹ * h ∈ U) : σ g x = σ h x := by
  rw [← hx _ eq,← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel_left]
  rw [hx _ eq]

theorem fixed_sum {x : X} (hx : x ∈ fixedSpace σ U) :
    ∑ g ∈ q.S, σ g x ∈ fixedSpace σ U := by
  intro u hu
  obtain ⟨p,hp⟩ := q.representatives.permute u hu
  rw [map_sum,← Finset.sum_coe_sort q.S,← Finset.sum_coe_sort q.S]
  apply Fintype.sum_equiv p
  intro d
  rw [← LinearEquiv.mul_apply,← map_mul]
  exact (on_cosets hx (hp d)).symm

include int red level direction full in
theorem line_sum [Fintype κ] (b : κ → O) (hb : ∀ t, r (b t) = t)
    {x : X} (hx : x ∈ fixedSpace σ U) :
    ∑ g ∈ q.S, σ g x = ∑ t : Option κ, σ (i (rep b t * dilation π)) x := by
  obtain ⟨e,h⟩ := lines q r int red i level direction full b hb
  let f : Option κ → q.S := fun t => ⟨q.rep (e t), q.mem.mpr ⟨_,rfl⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a c eq
      apply e.injective
      apply Subtype.ext
      rw [← q.rep_coset,← q.rep_coset]
      exact congrArg (fun z : q.S => QuotientGroup.mk z.val) eq
    rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := q.mem.mp hy
    obtain ⟨t,rfl⟩ := e.surjective z
    exact ⟨t,rfl⟩
  rw [← Finset.sum_coe_sort q.S]
  symm
  apply Fintype.sum_equiv (Equiv.ofBijective f bij)
  intro t
  exact (on_cosets hx (QuotientGroup.eq.mp ((q.rep_coset _).trans (h t)))).symm

end
end ACSP.ClassSet.Neighbor
