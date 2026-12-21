import ACSP.ChangeInvertedLevel
import ACSP.StrongApproximation

/-!
# Triviality of quotients finite on each group with one place inverted

The kernel contains all rational points in an open neighborhood of each
local factor by the congruence theorem with that place inverted. It is
therefore open on the rational group, and its closure contains all the
local factors. Density gives the assertion.
-/
namespace ACSP.Arithmetic
open Filter Topology
noncomputable section
variable {ι R A : Type} [Group R] [Group A] {L : LocalGroups ι}
    {ρ : R →* L.H} {S : Subgroup R}

theorem factors_dense (h : ∀ v, (L.factor v).incl.range ≤ adelic ρ S) :
    ∀ x : L.H, x ∈ adelic ρ S := by
  classical
  let D := adelic ρ S
  have piece (s : Set ι) (hs : s.Finite) (y : ∀ v, L.G v) :
      ∃ z ∈ D, (∀ v ∈ s, z v = y v) ∧ ∀ v ∉ s, z v = 1 := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨1,D.one_mem,by simp,fun _ _ => rfl⟩
    | @insert v s out _ ih =>
      obtain ⟨z,hz,hits,away⟩ := ih
      refine ⟨(L.factor v).incl (y v) * z,D.mul_mem (h v ⟨_,rfl⟩) hz,?_,?_⟩
      · intro w hw
        change (L.factor w).proj ((L.factor v).incl (y v)) * z w = y w
        rcases hw with rfl|inside
        · rw [(L.factor w).left,away w out,mul_one]
        rw [L.disjoint (show w ≠ v from fun e => out (e ▸ inside)),one_mul,hits w inside]
      intro w hw
      change (L.factor w).proj ((L.factor v).incl (y v)) * z w = 1
      rw [L.disjoint (show w ≠ v from fun e => hw (Or.inl e)),one_mul]
      exact away w fun m => hw (Or.inr m)
  have full : StrongApproximation (MonoidHom.id L.H) D (fun _ => ⊤) := by
    intro s hs y _ U near
    obtain ⟨z,hz,hits,away⟩ := piece s hs y
    refine ⟨z,hz,fun v hv => ?_,fun v hv => ?_⟩
    · change z v ∈ _
      rw [hits v hv]
      exact mem_of_mem_nhds (near v hv)
    change z v ∈ L.K v
    rw [away v hv]
    exact (L.K v).one_mem
  intro x
  have m := full.closure x (fun _ => Subgroup.mem_top _)
  rw [adelic,Subgroup.map_id] at m
  exact D.topologicalClosure_minimal le_rfl (Subgroup.isClosed_topologicalClosure _) m

variable [Nonempty ι]

theorem all_factors (dense : DenseRange ρ)
    (near : ∀ v, ∃ W : OpenSubgroup L.H,
      ∀ x : R, ρ x ∈ W.toSubgroup ⊔ (L.factor v).incl.range → x ∈ S) : S = ⊤ := by
  have h (v : ι) : (L.factor v).incl.range ≤ adelic ρ S := by
    obtain ⟨W,hw⟩ := near v
    let D := W.toSubgroup ⊔ (L.factor v).incl.range
    have op : IsOpen (D : Set L.H) := Subgroup.isOpen_of_mem_nhds D (g := 1)
      (mem_of_superset (W.isOpen.mem_nhds W.one_mem) (show W.toSubgroup ≤ D from le_sup_left))
    intro y hy
    apply mem_closure_iff.mpr
    intro P p yp
    obtain ⟨x,hx,m⟩ := dense.exists_mem_open (p.inter op)
      ⟨y,yp,(show (L.factor v).incl.range ≤ D from le_sup_right) hy⟩
    exact ⟨ρ x,hx,x,hw x m,rfl⟩
  obtain ⟨v⟩ := ‹Nonempty ι›
  obtain ⟨W,hw⟩ := near v
  refine top_unique fun x _ => ?_
  obtain ⟨_,hm,y,hy,rfl⟩ := mem_closure_iff.mp (factors_dense h (ρ x))
    {z | z⁻¹ * ρ x ∈ W} (W.isOpen.preimage (continuous_inv.mul continuous_const))
    (by simp)
  have a : ρ (y⁻¹*x) ∈ W := by rw [map_mul,map_inv]; exact hm
  have b : y⁻¹*x ∈ S := hw _ ((le_sup_left : W.toSubgroup ≤ _ ) a)
  simpa only [mul_inv_cancel_left] using S.mul_mem hy b

/-- A quotient can be infinite a priori. Finiteness is needed only
after restricting to the arithmetic groups with one place inverted. -/
theorem trivial_on_inverting (dense : DenseRange ρ) (csp : ∀ v, InvertedAt ρ v)
    (f : R →* A) (fin : ∀ v, ∃ U : OpenSubgroup L.H,
      Finite (f.comp ((U.toSubgroup ⊔ (L.factor v).incl.range).comap ρ).subtype).range) :
    ∀ x, f x = 1 := by
  suffices f.ker = ⊤ from fun x => MonoidHom.mem_ker.mp (by rw [this]; trivial)
  apply all_factors dense
  intro v
  obtain ⟨U,small⟩ := fin v
  let H := (L.factor v).incl.range
  let g := f.comp ((U.toSubgroup ⊔ H).comap ρ).subtype
  obtain ⟨W,test⟩ := (csp v).level U g.ker (Subgroup.finiteIndex_ker g)
  refine ⟨W ⊓ U,fun x hx => ?_⟩
  rw [OpenSubgroup.toSubgroup_inf] at hx
  have mem : x ∈ (U.toSubgroup ⊔ H).comap ρ :=
    sup_le_sup_right (α := Subgroup L.H) inf_le_right H hx
  exact test ⟨x,mem⟩ (sup_le_sup_right (α := Subgroup L.H) inf_le_left H hx)

theorem rational_finite_quotient (dense : DenseRange ρ) (csp : ∀ v, InvertedAt ρ v)
    [Finite A] (f : R →* A) : ∀ x, f x = 1 :=
  trivial_on_inverting dense csp f (fun _ => ⟨⊤,inferInstance⟩)

end
end ACSP.Arithmetic
