import ACSP.IntegralCorrection

/-!
# From a compact quotient and weak approximation to strong approximation

Take the inverse image under deletion of p of the closure of the
rational points with p deleted. This closed subgroup contains the
full factor at p. The other split factors give all corrections outside
a finite set. Finally use the definition of closure to return to a
single rational point.
-/
namespace ACSP.LocalGroups
open Detection NumberField IsDedekindDomain Matrix Sp.Line ClassSet FiniteIdeles
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F] {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {N : Norms (F := F) L}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

open Topology Filter RestrictedProduct Arithmetic
namespace Norms
variable {Γ : Subgroup N.ν.ker}

theorem Weak.dense (weak : N.Weak Γ) (v : Pl) :
    DenseRange ((N.coordinate v).comp Γ.subtype) := by
  classical
  intro x
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  apply mem_closure_iff_nhds.mpr
  intro U near
  let y (w : Pl) : L.G w := if e : w = v then e.symm ▸ x.val else 1
  let V (w : Pl) : Set (L.G w) := if e : w = v then e.symm ▸ U else Set.univ
  have a (w : Pl) (h : w ∈ ({v} : Set Pl)) : y w ∈ (N.n w).ker := by
    obtain rfl : w = v := h
    simp [y]
  have b (w : Pl) (h : w ∈ ({v} : Set Pl)) : V w ∈ 𝓝 (y w) := by
    obtain rfl : w = v := h
    simpa [V,y] using near
  obtain ⟨g,hg,hit⟩ := weak _ (Set.finite_singleton v) y a V b
  exact ⟨g.val v,by simpa [V] using hit v rfl,N.coordinate v g,⟨⟨g,hg⟩,rfl⟩,rfl⟩

variable (N) (p : HeightOneSpectrum (𝓞 F))
def omitAt : N.ν.ker →* L.H := N.ν.ker.subtype.comp (N.part p).outside

theorem omit_continuous : Continuous (N.omitAt p) := by
  have c : Continuous (N.part p).outside :=
    continuous_id.mul ((N.part_continuous p).comp (N.continuous_coordinate p)).inv
  exact continuous_subtype_val.comp c

theorem omit_eq (g : N.ν.ker) (v : Pl) (ne : v ≠ p) : N.omitAt p g v = g.val v := by
  change (N.coordinate v (g * ((N.part p).incl (N.coordinate p g))⁻¹)).val =
    (N.coordinate v g).val
  rw [map_mul,map_inv,N.part_disjoint _ ne,inv_one,mul_one]

variable {N p}
theorem approximate_away {R : Type} [Group R] (ρ : R →* N.ν.ker)
    (strong : StrongApproximation N.ν.ker.subtype
      ((ρ.range.map (N.omitAt p)).topologicalClosure.comap (N.omitAt p))
      (fun v => (N.n v).ker)) :
    StrongAway (N.ν.ker.subtype.comp ρ) (fun v => (N.n v).ker) p := by
  classical
  intro s fin away y hy U near
  obtain ⟨g,hg,hit,int⟩ := strong s fin y hy (fun v => interior (U v))
    (fun v hv => isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr (near v hv)))
  have cl : N.omitAt p g ∈ closure ((N.omitAt p) '' (ρ.range : Set N.ν.ker)) := hg
  let W := {z : L.H | ∀ v ∉ s, v ≠ p → z v ∈ L.K v}
  have op : IsOpen W := by
    have e : W = {z : L.H | ∀ v, (v ∉ s ∧ v ≠ p) → z v ∈ L.K v} := by
      ext z
      simp [W]
    rw [e]
    exact isOpen_forall_imp_mem (R := L.G) (A := fun v => (L.K v : Set (L.G v)))
      (fun v => (L.K v).isOpen) (p := fun v => v ∉ s ∧ v ≠ p)
  have win : W ∈ 𝓝 (N.omitAt p g) := op.mem_nhds (by
    intro v hv ne
    rw [N.omit_eq _ _ _ ne]
    exact int v hv)
  have cond : s.pi U ∈ 𝓝 (N.omitAt p g : ∀ v, L.G v) := by
    apply set_pi_mem_nhds fin
    intro v hv
    rw [N.omit_eq p g v (fun e => away (e ▸ hv))]
    exact mem_interior_iff_mem_nhds.mp (hit v hv)
  have inside : {z : L.H | ∀ v ∈ s, z v ∈ U v} ∈ 𝓝 (N.omitAt p g) :=
    continuous_coe.continuousAt cond
  obtain ⟨_,⟨hu,hw⟩,_,⟨r,rfl⟩,rfl⟩ := mem_closure_iff_nhds.mp cl _ (inter_mem inside win)
  refine ⟨r,fun v hv => ?_,fun v hv ne => ?_⟩
  · have e := hu v hv
    rw [N.omit_eq p (ρ r) v (fun e => away (e ▸ hv))] at e
    exact e
  have e := hw v hv ne
  rw [N.omit_eq p (ρ r) v ne] at e
  exact e

end Norms

theorem Split.strong_away {K R : Type} [NontriviallyNormedField K] [Group R]
    (p : Split N K) (ρ : R →* N.ν.ker)
    (cc : CompactClasses ρ.range) (weak : N.Weak ρ.range) (ord : N.StandardAlmostEverywhere)
    (inj : ∀ v, Function.Injective ((N.coordinate v).comp ρ.range.subtype)) :
    StrongAway (N.ν.ker.subtype.comp ρ) (fun v => (N.n v).ker) p.v := by
  let f := N.omitAt p.v
  let H := (ρ.range.map f).topologicalClosure.comap f
  have cl : IsClosed (H : Set N.ν.ker) :=
    (ρ.range.map f).isClosed_topologicalClosure.preimage (N.omit_continuous p.v)
  have sub : ρ.range ≤ H := fun g hg =>
    (ρ.range.map f).le_topologicalClosure ⟨g,hg,rfl⟩
  have contains (x) : (N.part p.v).incl x ∈ H := by
    change f _ ∈ (ρ.range.map f).topologicalClosure
    rw [show f ((N.part p.v).incl x) = 1 by
      unfold f Norms.omitAt
      rw [MonoidHom.comp_apply,Factor.outside_incl,map_one]]
    exact Subgroup.one_mem _
  exact Norms.approximate_away ρ (weak.strong sub
    (p.almost_all ord cl sub cc inj weak.dense contains))

end
end ACSP.LocalGroups
