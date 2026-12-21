import ACSP.LocalTransgression
import ACSP.ArithmeticTransgression

/-! # The number of invariant characters divides the local cohomology order -/
namespace ACSP.Kernel
open Topology Detection
attribute [local instance] conjugation
noncomputable section
variable {R G E L : Type} [Group R] [Group G] [Group E] [Group L]
    [TopologicalSpace E] [TopologicalSpace G] [TopologicalSpace L]
    {ρ : R →* G} {p : E →* G}

def circleGroup (E C : Type) [Group E] [Group C] [TopologicalSpace C]
    [MulDistribMulAction E C] : AddSubgroup (C → Circle) where
  carrier := circleCharacters E C
  zero_mem' := zero_circle
  add_mem' := by
    rintro f g ⟨a,c,i⟩ ⟨b,d,j⟩
    refine ⟨?_,c.add d,fun x y => by simp only [Pi.add_apply,i,j]⟩
    intro x y
    simp only [Pi.add_apply,a,b]
    abel
  neg_mem' := by
    rintro f ⟨a,c,i⟩
    exact ⟨fun x y => by simp [a,add_comm],c.neg,fun x y => by simp [i]⟩

theorem Transgressed.add {f g : circleGroup E p.ker} {b d : splitCocycles ρ}
    (h : Transgressed p f b) (k : Transgressed p g d) :
    Transgressed p (f+g : circleGroup E p.ker) (b+d) := by
  obtain ⟨t,c,ht,rt⟩ := h
  obtain ⟨s,a,hs,rs⟩ := k
  refine ⟨t+s,c.add a,fun x y => ?_,fun x => congrArg₂ (· + ·) (rt x) (rs x)⟩
  change (t x+s x)+(t y+s y)-(t (x*y)+s (x*y)) = b.val (p x,p y) + d.val (p x,p y)
  rw [← ht,← hs]
  abel

variable [SecondCountableTopology G] [BaireSpace L] [IsTopologicalGroup L]

theorem local_dvd_of_closure (v : Factor L G) (inc : Continuous v.incl) (pr : Continuous v.proj)
    (q : IsQuotientMap p)
    (full : let P := v.incl.range.comap p
            (p.ker : Set E) ⊆ closure ((⁅P,P⁆ : Subgroup E) : Set E))
    (exists_b : ∀ f : circleCharacters E p.ker, ∃ b : splitCocycles ρ, Transgressed p f b) :
    (circleCharacters E p.ker).ncard ∣ Nat.card (LocalH2 L) := by
  let b := fun f : circleGroup E p.ker => (exists_b f).choose
  have hb (f : circleGroup E p.ker) : Transgressed p f (b f) := (exists_b f).choose_spec
  let δ : circleGroup E p.ker →+ Meta ρ := AddMonoidHom.mk' (fun f => metaClass ρ (b f))
    (fun f g => ((hb (f+g)).unique q ((hb f).add (hb g))).trans (map_add _ _ _))
  let localMap := (toLocal ρ v inc).comp ((borelComparison ρ).comp δ)
  have inj : Function.Injective localMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    exact Subtype.ext (funext ((hb f).local_zero v inc pr q.continuous full hf))
  rw [← Nat.card_coe_set_eq]
  change Nat.card (circleGroup E p.ker) ∣ _
  exact AddSubgroup.card_dvd_of_injective localMap inj

end
end ACSP.Kernel

namespace ACSP.Arithmetic
open Topology Detection Kernel
attribute [local instance] Kernel.conjugation
noncomputable section
variable {R G L : Type} [Group R] [Group G] [Group L]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    [SecondCountableTopology G] [TopologicalSpace L] [IsTopologicalGroup L] [BaireSpace L]
    (ρ : R →* G) (U : OpenSubgroup G) (v : Factor L G)

theorem invariant_dvd_local [Group.IsPerfect L] (cp : IsCompact (U : Set G))
    (dense : DenseRange ρ) (csp : InvertedCSP ρ v.incl.range U)
    (inc : Continuous v.incl) (pr : Continuous v.proj) :
    (circleCharacters (GroupOf ρ U) (p ρ U).ker).ncard ∣ Nat.card (LocalH2 L) := by
  let H := v.incl.range
  let P := H.comap (p ρ U)
  have : H.Normal := v.normal
  have : Group.IsPerfect H := Group.IsPerfect.ofSurjective
    (f := v.incl.rangeRestrict) v.incl.rangeRestrict_surjective
  have ct : Continuous (p ρ U) := projection_continuous _ _
  obtain ⟨onto,op,_⟩ := properties ρ U cp dense
  have := compact_kernel ρ U cp
  exact local_dvd_of_closure v inc pr (op.isQuotientMap ct onto)
    (inverted_closure ρ (p ρ U) (j ρ U) (fun _ => rfl) U H ct
      (rational_dense _ _) (compact ρ U cp) csp (⁅P,P⁆) (perfect_image (p ρ U) H onto))
    (cocycle_of_character (ρ := ρ) (j ρ U) (fun _ => rfl)
      ct op onto (level ρ U) (level_open ρ U) (compact ρ U cp))

end
end ACSP.Arithmetic
