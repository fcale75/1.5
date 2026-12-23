import ACSP.InvariantLocalOrder

/-! # The transgressed class on a long root

The restriction to the plane detects a nonzero invariant character.
We work throughout with circle coefficients, so that Moore's restriction
theorem applies directly.
-/
namespace ACSP.Kernel
open Topology Detection
attribute [local instance] conjugation
noncomputable section
variable {R G E L P : Type} [Group R] [Group G] [Group E] [Group L] [Group P]
    [TopologicalSpace G] [TopologicalSpace E] [TopologicalSpace L] [TopologicalSpace P]
    {ρ : R →* G} {p : E →* G}

def planeRestriction (i : P →* L) (ci : Continuous i) : LocalH2 L →+ LocalH2 P := by
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  exact restrictClass (1 : Unit →* L) i ci.measurable

variable [IsTopologicalGroup G] [SecondCountableTopology G] [BaireSpace G]
    [Group.IsPerfect R] {f : circleCharacters E p.ker} {b : splitCocycles ρ}

theorem Transgressed.nonzero_borel (j : R →* E) (dense : DenseRange j)
    (ct : Continuous p) (h : Transgressed p f b) (ne : f.val ≠ 0) :
    borelComparison ρ (metaClass ρ b) ≠ 0 := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have hz : Transgressed p (⟨0,zero_circle⟩ : circleCharacters E p.ker)
      (0 : splitCocycles ρ) := ⟨0,continuous_const,by simp,fun _ => rfl⟩
  intro bad
  change comparison ρ (metaClass ρ b) = 0 at bad
  have e : comparison ρ (metaClass ρ b) = comparison ρ (metaClass ρ 0) :=
    bad.trans (by rw [map_zero,map_zero])
  obtain ⟨χ,hχ,res⟩ := Transgressed.fiber ct h hz (comparison_injective ρ e)
  apply ne
  funext z
  have val : f.val z - 0 = (χ z.val).toAdd := res z
  rw [sub_zero,perfect_completion j dense χ hχ] at val
  exact val

theorem Transgressed.no_plane_splitting [Group.IsPerfect L]
    (j : R →* E) (dense : DenseRange j) (ct : Continuous p)
    (h : Transgressed p f b) (ne : f.val ≠ 0)
    (v : Factor L G) [v.incl.range.Normal] (inc : Continuous v.incl) (pr : Continuous v.proj)
    (away : Subsingleton (MeasurableMeta ((QuotientGroup.mk' v.incl.range).comp ρ)))
    (i : P →* L) (ci : Continuous i) (moore : Function.Injective (planeRestriction i ci))
    (u : P → Circle) (cu : Continuous u)
    (split : ∀ x y, b.val (v.incl (i x),v.incl (i y)) = u x + u y - u (x*y)) : False := by
  apply h.nonzero_borel j dense ct ne
  apply toLocal_injective ρ v inc pr away
  apply moore
  rw [map_zero,map_zero]
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  change (↑(restrictBorel (1 : Unit →* L) i ci.measurable
    (restrictBorel ρ v.incl inc.measurable (forgetContinuity ρ b))) :
      BorelKernel (1 : Unit →* P)) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  exact ⟨u,cu.measurable,split⟩

end
end ACSP.Kernel
