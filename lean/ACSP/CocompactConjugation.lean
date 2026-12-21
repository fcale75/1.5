import ACSP.ReplaceFactor
import ACSP.DefiniteQuotient
import ACSP.NormalSubgroups

/-!
# Conjugating near the identity in a cocompact subgroup

Let L be a direct factor of A. Suppose a closed cocompact subgroup H
meets L only in the center of L. Fix a compact open subgroup V of L.
A sufficiently small element of H cannot first leave V in the L
coordinate under successive conjugations by a compact set of generators.
It suffices that the conjugating subgroup has compact representatives
modulo H. In particular this works for a single quaternionic axis.
Indeed the possible first exits lie in a compact set disjoint from the
center. Compact representatives for H make the exclusion uniform.
-/
namespace ACSP.Detection.Factor
open Topology Filter Subgroup ClassSet
noncomputable section
variable {A L : Type} [Group A] [Group L] [TopologicalSpace A] [TopologicalSpace L]
    [IsTopologicalGroup A] [IsTopologicalGroup L] {H : Subgroup A}
    (v : Factor L A) (inc : Continuous v.incl) (pr : Continuous v.proj)

omit [TopologicalSpace A] [TopologicalSpace L] in
theorem conjugate_incl (a : A) (x : L) :
    a * v.incl x * a⁻¹ = v.incl (v.proj a * x * (v.proj a)⁻¹) := by
  let b := v.incl (v.proj a)
  have e : v.proj (b⁻¹ * a) = 1 := by unfold b; rw [map_mul,map_inv,v.left,inv_mul_cancel]
  have f := (v.apart x _ e).eq
  have m := congrArg (fun y => b * y * a⁻¹) f
  rw [map_mul,map_mul,map_inv]
  change a * v.incl x * a⁻¹ = b * v.incl x * b⁻¹
  simpa [mul_assoc] using m.symm

/-- Compact representatives for the elements of R viewed in A modulo H. -/
def CompactModulo (H : Subgroup A) (R : Subgroup L) : Prop :=
  ∃ C : Set A, IsCompact C ∧ ∀ a ∈ R.map v.incl, ∃ g ∈ H, ∃ k ∈ C, a = g*k

variable {R : Subgroup L}

omit [IsTopologicalGroup L] in
include inc in
theorem exclude (cl : IsClosed (H : Set A)) (cc : v.CompactModulo H R)
    (central : H.comap v.incl ≤ center L)
    (D : Set L) (cp : IsCompact D) (off : ∀ d ∈ D, d ∉ center L) :
    ∀ᶠ u : A in 𝓝 1, ∀ d ∈ D, ∀ a ∈ R.map v.incl, a * (u * v.incl d) * a⁻¹ ∉ H := by
  obtain ⟨C,c,cover⟩ := cc
  let f : (A × L) × A → A := fun p => p.1.1 * (p.2 * v.incl p.1.2) * p.1.1⁻¹
  have cf : Continuous f :=
    (continuous_fst.fst.mul (continuous_snd.mul (inc.comp continuous_fst.snd))).mul
      continuous_fst.fst.inv
  have sub : (C ×ˢ D) ×ˢ ({1} : Set A) ⊆ {p | f p ∈ H}ᶜ := by
    rintro ⟨⟨k,d⟩,u⟩ ⟨⟨_,hd⟩,hu⟩ h
    change u = 1 at hu
    subst u
    change k * (1 * v.incl d) * k⁻¹ ∈ H at h
    rw [one_mul,v.conjugate_incl] at h
    have z := central (show v.proj k * d * (v.proj k)⁻¹ ∈ H.comap v.incl from h)
    apply off d hd
    simpa [mul_assoc] using (inferInstance : (center L).Normal).conj_mem _ z (v.proj k)⁻¹
  obtain ⟨_,U,_,op,inside,one,avoid⟩ :=
    generalized_tube_lemma (c.prod cp) isCompact_singleton (cl.preimage cf).isOpen_compl sub
  filter_upwards [op.mem_nhds (one rfl)] with u hu
  intro d hd a ha h
  obtain ⟨g,hg,k,hk,rfl⟩ := cover a ha
  apply avoid (show ((k,d),u) ∈ _ from ⟨inside ⟨hk,hd⟩,hu⟩)
  change k * (u * v.incl d) * k⁻¹ ∈ H
  simpa [mul_assoc] using H.mul_mem (H.inv_mem hg) (H.mul_mem h hg)

omit [TopologicalSpace A] [TopologicalSpace L] in
theorem outside_proj (a : A) : v.outside a * v.incl (v.proj a) = a :=
  inv_mul_cancel_right _ _

include inc pr in
theorem bounded_subgroup (cl : IsClosed (H : Set A)) (cc : v.CompactModulo H R)
    (central : H.comap v.incl ≤ center L)
    (V : OpenSubgroup L) (cp : IsCompact (V : Set L)) (S : Set L) (cs : IsCompact S)
    (gen : Subgroup.closure S = R) :
    ∀ᶠ h : A in 𝓝 1, h ∈ H → ∀ x ∈ R, x * v.proj h * x⁻¹ ∈ V := by
  let T := S ∪ Inv.inv '' S
  let D := (fun p : L × L => p.1 * p.2 * p.1⁻¹) '' (T ×ˢ (V : Set L)) \ (V : Set L)
  have cd : IsCompact D :=
    (((cs.union (cs.image continuous_inv)).prod cp).image
      ((continuous_fst.mul continuous_snd).mul continuous_fst.inv)).diff V.isOpen
  have off : ∀ d ∈ D, d ∉ center L := by
    rintro _ ⟨⟨⟨s,l⟩,⟨_,hl⟩,rfl⟩,out⟩ hz
    have e := mem_center_iff.mp hz s⁻¹
    change s⁻¹ * (s * l * s⁻¹) = s * l * s⁻¹ * s⁻¹ at e
    have eq : l = s * l * s⁻¹ := by
      apply mul_right_cancel (b := s⁻¹)
      simpa only [← mul_assoc, inv_mul_cancel, one_mul] using e
    apply out
    change s * l * s⁻¹ ∈ V
    rw [← eq]
    exact hl
  have co : Continuous v.outside := continuous_id.mul (inc.comp pr).inv
  have ex := v.exclude inc cl cc central D cd off
  have near := (co.tendsto 1).eventually (by rw [map_one]; exact ex)
  filter_upwards [near, pr.continuousAt (V.isOpen.mem_nhds (by rw [map_one]; exact V.one_mem))]
    with h avoid initial
  intro hh x hx
  have step (s : L) (hs : s ∈ T) (y : L) (sy : s*y ∈ R) (hy : y * v.proj h * y⁻¹ ∈ V) :
      s * y * v.proj h * (s*y)⁻¹ ∈ V := by
    by_contra out
    have mem : s * y * v.proj h * (s*y)⁻¹ ∈ D :=
      ⟨⟨⟨s,_⟩,⟨hs,hy⟩,by simp [mul_assoc]⟩,out⟩
    apply avoid _ mem (v.incl (s*y))⁻¹ ((R.map v.incl).inv_mem ⟨s*y,sy,rfl⟩)
    rw [map_mul v.incl (s*y*v.proj h), map_mul v.incl (s*y) (v.proj h), map_inv]
    have a := (v.apart (s*y) (v.outside h) (by
      change v.proj (h * (v.incl (v.proj h))⁻¹) = 1
      rw [map_mul,map_inv,v.left,mul_inv_cancel])).eq
    rw [← mul_assoc (v.outside h), ← mul_assoc (v.outside h), ← a,
      mul_assoc (v.incl (s*y)) (v.outside h), v.outside_proj]
    rw [inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel,one_mul,inv_mul_cancel_right]
    exact hh
  have gen' : Subgroup.closure S ≤ R := gen.le
  exact Subgroup.closure_induction_left (p := fun x _ => x * v.proj h * x⁻¹ ∈ V)
    (by simpa using initial) (fun s hs y hy =>
      step s (.inl hs) y (gen' (mul_mem (subset_closure hs) hy)))
    (fun s hs y hy => step s⁻¹ (.inr ⟨s,hs,rfl⟩) y
      (gen' (mul_mem (inv_mem (subset_closure hs)) hy))) (gen.ge hx)

include inc pr in
theorem bounded_conjugates (cl : IsClosed (H : Set A)) (cc : CompactClasses H)
    (central : H.comap v.incl ≤ center L)
    (V : OpenSubgroup L) (cp : IsCompact (V : Set L)) (S : Set L) (cs : IsCompact S)
    (gen : Subgroup.closure S = ⊤) :
    ∀ᶠ h : A in 𝓝 1, h ∈ H → ∀ x : L, x * v.proj h * x⁻¹ ∈ V := by
  obtain ⟨C,c,cover⟩ := cc
  have reps : v.CompactModulo H ⊤ := ⟨C,c,fun a _ => cover a⟩
  filter_upwards [v.bounded_subgroup inc pr cl reps central V cp S cs gen] with h good
  exact fun hh x => good hh x (mem_top _)

end
end ACSP.Detection.Factor
