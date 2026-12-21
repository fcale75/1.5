import ACSP.ArithmeticLevel

/-!
# Extending a homomorphism from an open subgroup

It is enough to know a continuous extension on one open subgroup.
Every coset meets the dense image. Translating by a rational point
defines compatible continuous maps on the cosets. The group law
then follows by density.
-/
namespace ACSP.Arithmetic
open Filter Topology
noncomputable section
variable {R E H : Type*} [Group R] [Group E] [Group H]
    [TopologicalSpace E] [TopologicalSpace H] [IsTopologicalGroup E]
    [IsTopologicalGroup H] [T2Space H] (j : R →* E) (d : R →* H)
    (U : Subgroup E) (f : U →* H)

omit [IsTopologicalGroup H] [T2Space H] [TopologicalSpace H] in
theorem choose_coset (dense : DenseRange j) (op : IsOpen (U : Set E)) (x : E) :
    ∃ r : R, (j r)⁻¹ * x ∈ U := by
  have c : Continuous (fun y : E => y⁻¹*x) := continuous_id.inv.mul continuous_const
  exact dense.exists_mem_open (op.preimage c)
    ⟨x,by change x⁻¹*x ∈ U; rw [inv_mul_cancel]; exact U.one_mem⟩

omit [IsTopologicalGroup E] [TopologicalSpace E] [IsTopologicalGroup H] [T2Space H]
    [TopologicalSpace H] in
theorem coset_value (compat : ∀ (r : R) (h : j r ∈ U), f ⟨j r,h⟩ = d r)
    (x : E) (r s : R) (hr : (j r)⁻¹ * x ∈ U) (hs : (j s)⁻¹ * x ∈ U) :
    d r * f ⟨(j r)⁻¹ * x,hr⟩ = d s * f ⟨(j s)⁻¹ * x,hs⟩ := by
  let u : U := ⟨_,hr⟩
  let v : U := ⟨_,hs⟩
  have eq : j (r⁻¹*s) = (u*v⁻¹).val := by
    change j (r⁻¹*s) = ((j r)⁻¹*x) * ((j s)⁻¹*x)⁻¹
    rw [map_mul,map_inv]
    group
  have h : j (r⁻¹*s) ∈ U := eq.symm ▸ (u*v⁻¹).property
  have a : f (u*v⁻¹) = d (r⁻¹*s) := by
    rw [← compat _ h,show (⟨j (r⁻¹*s),h⟩ : U) = u*v⁻¹ from Subtype.ext eq]
  rw [map_mul,map_inv,map_mul,map_inv] at a
  change d r * f u = d s * f v
  rw [← mul_inv_eq_iff_eq_mul,mul_assoc,a,mul_inv_cancel_left]

theorem extend_from_open (dense : DenseRange j) (op : IsOpen (U : Set E))
    (ct : Continuous f) (compat : ∀ (r : R) (h : j r ∈ U), f ⟨j r,h⟩ = d r) :
    ∃ F : E →* H, Continuous F ∧ ∀ r, F (j r) = d r := by
  choose a h using choose_coset j U dense op
  let F := fun x => d (a x) * f ⟨_,h x⟩
  have loc (x : E) (r : R) (hr : (j r)⁻¹*x ∈ U) : F x = d r * f ⟨_,hr⟩ :=
    coset_value j d U f compat x _ _ (h x) hr
  have eq (r : R) : F (j r) = d r := by
    rw [loc _ r (by simp)]
    simp
    exact map_one f
  have c : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    let g := fun y : E => (j (a x))⁻¹ * y
    have cg : Continuous g := continuous_const.mul continuous_id
    let V := g ⁻¹' (U : Set E)
    have o : IsOpen V := op.preimage cg
    let y : V := ⟨x,h x⟩
    have cv : Continuous (fun z : V => F z.val) := by
      have e : (fun z : V => F z.val) = fun z : V => d (a x) * f ⟨g z.val,z.property⟩ :=
        funext fun z => loc z.val _ z.property
      rw [e]
      exact continuous_const.mul (ct.comp ((cg.comp continuous_subtype_val).subtype_mk _))
    exact (o.isOpenEmbedding_subtypeVal.continuousAt_iff (x := y)).mp cv.continuousAt
  have mul (x y : E) : F (x*y) = F x * F y := by
    refine dense.induction_on x (isClosed_eq (c.comp (continuous_id.mul continuous_const))
      (c.mul continuous_const)) ?_
    intro r
    refine dense.induction_on y (isClosed_eq (c.comp (continuous_const.mul continuous_id))
      (continuous_const.mul c)) ?_
    intro s
    rw [← map_mul,eq,eq,eq,map_mul]
  exact ⟨⟨⟨F,by simpa using eq 1⟩,mul⟩,c,eq⟩

end
end ACSP.Arithmetic
