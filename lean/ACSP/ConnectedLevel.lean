import ACSP.NextLevel

/-!
# The connected component at the next level

The subgroup of the adelic quotient is supported at the places
over t. Its preimage in the arithmetic completion therefore retains
the direct limit over the other places.
-/
namespace ACSP.Depth.Level
open Kernel Picard Filter Topology Frequency
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous

variable {F k I L E A : Type*} [Field F] [Field k] [Group L] [TopologicalSpace L]
    [TopologicalSpace F] {O : Subring F} {t m : ℕ} [Fact t.Prime]
    {r : O →+* ZMod t} {ψ : F → kˣ} {ψ₀ : ZMod t → kˣ}
    [Group E] [Group A] [TopologicalSpace E] [TopologicalSpace A]
    [IsTopologicalGroup E] [IsTopologicalGroup A] {p : E →* A} {ι : L →* A}
    (M : Level O I t m L) (ht : (t:F) ≠ 0)

noncomputable abbrev image (ht : (t:F) ≠ 0) (r : O →+* ZMod t) (ι : L →* A) :=
  (M.nextLevel ht r).map ι

omit [TopologicalSpace A] [IsTopologicalGroup A] in
theorem normalizes (l : L) (a : A) (ha : a ∈ M.image ht r ι) :
    (ι l)⁻¹ * a * ι l ∈ M.image ht r ι := by
  obtain ⟨h,hh,rfl⟩ := ha
  have n : (M.nextLevel ht r).Normal := inferInstance
  exact ⟨l⁻¹*h*l,by simpa using n.conj_mem h hh l⁻¹,by rw [map_mul,map_mul,map_inv]⟩

variable [Fintype I] [IsTopologicalRing F] [CompactSpace O] [T2Space F] [CompactSpace L]
    [TotallyDisconnectedSpace E] [TotallyDisconnectedSpace A]

theorem at_component (H : Conductor (t:O) r ψ ψ₀) (tk : (t:k) ≠ 0)
    (lim : Tendsto (fun n : ℕ => (t:F)^n) atTop (𝓝 0))
    (onto : Function.Surjective p) (proper : IsProperMap p) (op : IsOpenMap p)
    (ct : Continuous ι) {f : V p.ker k} (nf : f ≠ 0)
    (eig : Eigen ((adelicV k onto (ker_inner p)).comp ι) (M.character ht H.add H.trivial) f) :
    ∃ x : V ((M.image ht r ι).comap p) k, x ≠ 0 ∧
      Levels.CharacterAt p (M.image ht r ι) ι (M.character ht H.add H.trivial) x := by
  have cp : CompactSpace (M.image ht r ι) := by
    apply isCompact_iff_compactSpace.mp
    rw [image,Subgroup.coe_map]
    exact (isCompact_iff_compactSpace.mpr (M.next_compact ht H)).image ct
  have pow (a : M.image ht r ι) : Tendsto (fun n : ℕ => a^(t^n)) atTop (𝓝 1) := by
    obtain ⟨h,_,eh⟩ := a.property
    apply tendsto_subtype_rng.mpr
    have e := (ct.tendsto 1).comp (M.contract lim h)
    simpa only [Function.comp_def,map_pow,map_one,eh,Subgroup.coe_pow,Subgroup.coe_one] using e
  refine Levels.descend onto op tk pow (M.normalizes ht) eig proper ?_ nf
  rintro a ⟨h,hh,e⟩
  exact ⟨h,e,M.next_trivial ht H h hh⟩

end ACSP.Depth.Level
