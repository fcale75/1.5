import ACSP.CentralAfterInverting
import ACSP.CocycleFibers
import ACSP.MetaplecticRestriction

/-! # Detection of invariant characters by restriction at one place

Let P be the preimage of the local group L. A local splitting of the
transgressed class gives a continuous character on P extending the
original character of C. It vanishes on the closure of [P,P], which
contains C by the congruence subgroup theorem with this place inverted.
-/
namespace ACSP.Kernel
open Topology Detection
attribute [local instance] conjugation
noncomputable section
variable {R G E L : Type} [Group R] [Group G] [Group E] [Group L]
    [TopologicalSpace G] [TopologicalSpace E] [TopologicalSpace L]
    [IsTopologicalGroup L] [BaireSpace L]
    [SecondCountableTopology G]
    {ρ : R →* G} {p : E →* G} (v : Factor L G)

private theorem zero_on_commutators (P : Subgroup E) (t : E → Circle) (c : Continuous t)
    (add : ∀ x ∈ P, ∀ y ∈ P, t (x*y) = t x + t y) :
    ∀ x ∈ closure ((⁅P,P⁆ : Subgroup E) : Set E), t x = 0 := by
  let χ := MonoidHom.mk' (fun x : P => Multiplicative.ofAdd (t x.val))
    (fun x y => congrArg Multiplicative.ofAdd (add _ x.property _ y.property))
  have h : (commutator P).map P.subtype = ⁅P,P⁆ := by
    rw [commutator_def,Subgroup.map_commutator,Subgroup.map_top,Subgroup.range_subtype]
  have sub : ((⁅P,P⁆ : Subgroup E) : Set E) ⊆ {x | t x = 0} := by
    rw [← h]
    rintro _ ⟨y,hy,rfl⟩
    exact show χ y = 1 from Abelianization.commutator_subset_ker χ hy
  exact fun _ hx => closure_minimal sub (isClosed_eq c continuous_const) hx

def borelComparison (ρ : R →* G) : Meta ρ →+ MeasurableMeta ρ := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  exact comparison ρ

theorem Transgressed.zero_on_closure (inc : Continuous v.incl) (pr : Continuous v.proj)
    (ct : Continuous p)
    {f : circleCharacters E p.ker} {b : splitCocycles ρ} (h : Transgressed p f b)
    (z : toLocal ρ v inc (borelComparison ρ (metaClass ρ b)) = 0) (x : p.ker)
    (hx : let P := v.incl.range.comap p
          x.val ∈ closure ((⁅P,P⁆ : Subgroup E) : Set E)) : f.val x = 0 := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  change (↑(restrictBorel ρ v.incl inc.measurable (forgetContinuity ρ b)) :
    BorelKernel (1 : Unit →* L)) = 0 at z
  rw [QuotientAddGroup.eq_zero_iff] at z
  obtain ⟨u,mu,hu⟩ := z
  have rel (x y : L) : b.val (v.incl x,v.incl y) = u x + u y - u (x*y) := hu x y
  have one : u 1 = 0 := by simpa [b.property.2.1] using (rel 1 1).symm
  have cu : Continuous u := cochain_continuous mu
    (b.property.1.comp ((inc.comp continuous_fst).prodMk (inc.comp continuous_snd)))
    (fun x y => (rel x y).symm)
  obtain ⟨t,c,ht,rt⟩ := h
  let P := v.incl.range.comap p
  let w := fun x => t x - u (v.proj (p x))
  have add (x : E) (hx : x ∈ P) (y : E) (hy : y ∈ P) : w (x*y) = w x + w y := by
    obtain ⟨a,ha⟩ := hx
    obtain ⟨d,hd⟩ := hy
    have e := ht x y
    rw [← ha,← hd,rel] at e
    unfold w
    rw [map_mul,map_mul,← ha,← hd,v.left,v.left]
    rw [show t (x*y) = t x + t y - (u a + u d - u (a*d)) by rw [← e,sub_sub_cancel]]
    abel
  have kill := zero_on_commutators P w (c.sub (cu.comp (pr.comp ct))) add x.val hx
  unfold w at kill
  rwa [rt,MonoidHom.mem_ker.mp x.property,map_one,one,sub_zero] at kill

theorem Transgressed.local_zero (inc : Continuous v.incl) (pr : Continuous v.proj)
    (ct : Continuous p)
    (full : let P := v.incl.range.comap p
            (p.ker : Set E) ⊆ closure ((⁅P,P⁆ : Subgroup E) : Set E))
    {f : circleCharacters E p.ker} {b : splitCocycles ρ} (h : Transgressed p f b)
    (z : toLocal ρ v inc (borelComparison ρ (metaClass ρ b)) = 0) : ∀ x, f.val x = 0 := by
  exact fun x => h.zero_on_closure v inc pr ct z x (full x.property)

end
end ACSP.Kernel
