import ACSP.OneInversionPerfect
import ACSP.InvertedKernel

/-! # A single kernel suffices to test rational quadratic characters

A rational quadratic character extends to the arithmetic completion.
If squaring is surjective on the kernel, this extension kills the kernel,
so its open kernel projects to an open congruence level.
-/
namespace ACSP.Arithmetic
open Topology Characters
noncomputable section
variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G]
    {ρ : R →* G}

theorem quadratic_of_squares (dense : DenseRange ρ) (U : OpenSubgroup G)
    (cp : IsCompact (U : Set G)) (sq : ∀ x : (p ρ U).ker, ∃ y : (p ρ U).ker, y ^ 2 = x) :
    QuadraticCongruence ρ := by
  intro f two
  have := torsion_character f (fun x => by rw [show 4 = 2*2 from rfl,pow_mul,two,one_pow])
  let : TopologicalSpace f.range := ⊥
  have : DiscreteTopology f.range := ⟨rfl⟩
  obtain ⟨F,ct,diag⟩ := extend_lattice ρ U cp f.rangeRestrict ⊤ (Set.finite_univ.isCompact)
    (fun _ => Subgroup.mem_top _)
  have kill (a : f.range) : a ^ 2 = 1 := by
    obtain ⟨_,x,rfl⟩ := a
    exact Subtype.ext (two x)
  have le : (p ρ U).ker ≤ F.ker := by
    intro x hx
    obtain ⟨y,eq⟩ := sq ⟨x,hx⟩
    have e : y.val ^ 2 = x := congrArg Subtype.val eq
    rw [MonoidHom.mem_ker,← e,map_pow,kill]
  have op : IsOpen (F.ker : Set (GroupOf ρ U)) :=
    (isOpen_discrete ({1} : Set f.range)).preimage ct
  let W : OpenSubgroup G := ⟨F.ker.map (p ρ U),(properties ρ U cp dense).2.1 _ op⟩
  refine ⟨W,fun x hx => ?_⟩
  obtain ⟨a,ha,eq⟩ := hx
  have m : a⁻¹ * j ρ U x ∈ (p ρ U).ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,eq]
    exact inv_mul_cancel _
  have h := MonoidHom.mem_ker.mp (le m)
  rw [map_mul,map_inv,MonoidHom.mem_ker.mp ha,inv_one,one_mul,diag] at h
  exact congrArg (fun z : f.range => z.val) h

omit [T2Space G] in
theorem quadratic_away (dense : DenseRange ρ) (H : Subgroup G) [H.Normal]
    [IsClosed (H : Set G)] (U : OpenSubgroup G) (cp : IsCompact (U : Set G))
    (sq : let K := (p ((QuotientGroup.mk' H).comp ρ) (awayLevel U H)).ker
          ∀ x : K, ∃ y : K, y ^ 2 = x) : QuadraticCongruence ρ := by
  have := away_disconnected U H cp
  let q := QuotientGroup.mk' H
  have ct : Continuous q := QuotientGroup.continuous_mk
  have cv : IsCompact (awayLevel U H : Set (G ⧸ H)) := cp.image ct
  have d : DenseRange (q.comp ρ) := (QuotientGroup.mk'_surjective H).denseRange.comp dense ct
  intro f two
  obtain ⟨W,test⟩ := quadratic_of_squares d (awayLevel U H) cv sq f two
  exact ⟨⟨W.toSubgroup.comap q,W.isOpen.preimage ct⟩,fun x hx => test x hx⟩

end
end ACSP.Arithmetic
