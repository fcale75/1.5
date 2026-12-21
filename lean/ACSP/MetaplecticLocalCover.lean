import ACSP.MetaplecticInflation
import ACSP.PerfectDoubleCover

/-! # Restriction to a nonsplit local double cover -/
namespace ACSP.Kernel
open ACSP.Detection Topology
noncomputable section
variable {R G L : Type} [Group R] [Group G] [Group L]

attribute [local instance] conjugation
variable [TopologicalSpace G] [SecondCountableTopology G]
    [TopologicalSpace L] [IsTopologicalGroup L] [BaireSpace L] [Group.IsPerfect L]
    {ρ : R →* G} (v : Factor L G) (inc : Continuous v.incl)
    {E D : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    {p : E →* G} {q : D →* L} {σ : D}
    (cover : Cover.DoubleCover q σ)
    (i : D →* E) (ci : Continuous i) (square : ∀ x, p (i x) = v.incl (q x))

include cover ci square
omit [IsTopologicalGroup E] in
theorem cover_restriction {b : splitCocycles ρ}
    (t : E → Circle) (ct : Continuous t)
    (eq : ∀ x y, t x + t y - t (x*y) = b.val (p x,p y))
    (nt : t (i σ) ≠ 0) :
    ∃ z : MeasurableMeta ρ, toLocal ρ v inc z ≠ 0 := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  refine ⟨comparison ρ (metaClass ρ b),fun zero => ?_⟩
  change (↑(restrictBorel ρ v.incl inc.measurable (forgetContinuity ρ b)) :
    BorelKernel (1 : Unit →* L)) = 0 at zero
  rw [QuotientAddGroup.eq_zero_iff] at zero
  obtain ⟨u,mu,hu⟩ := zero
  have h (x y : L) : b.val (v.incl x,v.incl y) = u x + u y - u (x*y) := hu x y
  have cu : Continuous u := cochain_continuous mu
    (b.property.1.comp ((inc.comp continuous_fst).prodMk (inc.comp continuous_snd)))
    (fun x y => (h x y).symm)
  let a := fun x => t (i x) - u (q x)
  have add (x y : D) : a (x*y) = a x + a y := by
    have w := eq (i x) (i y)
    rw [square,square,h] at w
    unfold a
    rw [map_mul,map_mul,← sub_sub_cancel (t (i x) + t (i y)) (t (i x * i y)),w]
    abel
  let χ := MonoidHom.mk' (fun x => Multiplicative.ofAdd (a x))
    (fun x y => congrArg Multiplicative.ofAdd (add x y))
  have cχ : Continuous χ := (ct.comp ci).sub (cu.comp cover.continuous)
  have le : (commutator D).topologicalClosure ≤ χ.ker :=
    Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker χ)
      (isClosed_singleton.preimage cχ)
  have one : u 1 = 0 := by simpa [b.property.2.1] using (h 1 1).symm
  rw [cover.derived] at le
  have z : t (i σ) - u (q σ) = 0 :=
    congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp (le (Subgroup.mem_top σ)))
  rw [(cover.ker σ).mpr (Or.inr rfl),one,sub_zero] at z
  exact nt z

variable [TotallyDisconnectedSpace E] [CompactSpace p.ker]

theorem local_cover_class (cen : p.ker ≤ Subgroup.center E)
    (j : R →* E) (eq : ∀ r, p (j r) = ρ r)
    (ct : Continuous p) (op : IsOpenMap p) (onto : Function.Surjective p)
    (U : OpenSubgroup E) (cp : IsCompact (U : Set E)) (ne : i σ ≠ 1) :
    ∃ z : MeasurableMeta ρ, toLocal ρ v inc z ≠ 0 := by
  have mem : i σ ∈ p.ker := by
    rw [MonoidHom.mem_ker,square,(cover.ker σ).mpr (Or.inr rfl),map_one]
  obtain ⟨f,nf⟩ := detect_central cen ⟨_,mem⟩ ne
  obtain ⟨b,t,c,h,r⟩ := cocycle_of_character j eq ct op onto U.toSubgroup U.isOpen cp f
  exact cover_restriction v inc cover i ci square t c h (by rw [r ⟨_,mem⟩]; exact nf)

end
end ACSP.Kernel

