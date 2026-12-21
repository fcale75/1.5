import ACSP.StabilizerCommutator
import ACSP.InvertedKernel
import ACSP.SecondApproximation

/-!
# Centrality at the second split place

The two groups here are the plane and the stabilizer of its last vector.
For the latter we form the congruence kernel using its own adelic closure.
-/
namespace ACSP.Arithmetic
open Topology Kernel Detection
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain Sp HamiltonSplit
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {G R L ι : Type} [Group R] [Group G] [Group L] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]

def CentralModulo (ρ : R →* G) (H : Subgroup G) : Prop :=
  ∃ _ : H.Normal, ∃ W : OpenSubgroup G, IsCompact (W : Set G) ∧
    (p ((QuotientGroup.mk' H).comp ρ) (awayLevel W H)).ker ≤ Subgroup.center _

theorem CentralModulo.centrality [Group.IsPerfect L] (ρ : R →* G) (U : OpenSubgroup G)
    (v : Factor L G) (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (perf : Dense (commutator G : Set G)) (cl : IsClosed (v.incl.range : Set G))
    (central : CentralModulo ρ v.incl.range) :
    Centrality (p ρ U).ker (p ρ U) v.incl.range := by
  obtain ⟨h,W,cw,cen⟩ := central
  have : Group.IsPerfect v.incl.range := Group.IsPerfect.ofSurjective
    (f := v.incl.rangeRestrict) v.incl.rangeRestrict_surjective
  obtain ⟨onto,op,_⟩ := properties ρ U cp dense
  exact central_of_double (p ρ U) v (projection_continuous _ _) onto op perf
    (commutator_in_closure ρ U W _ cp cw dense cen _ (perfect_image (p ρ U) _ onto))

variable {M : LocalGroups ι}

def CentralInSubgroup (ρ : R →* M.H) (S : Subgroup R) (v : ι) : Prop :=
  CentralModulo (diagonal ρ S) ((M.factor v).incl.range.comap (adelic ρ S).subtype)

theorem InvertedAt.centralInSubgroup {ρ : R →* M.H} {S : Subgroup R} {v : ι}
    (h : InvertedAt (ρ.comp S.subtype) v)
    (part : ∀ g : S, (M.factor v).incl ((M.factor v).proj (ρ g.val)) ∈ adelic ρ S) :
    CentralInSubgroup ρ S v := by
  have n := (M.factor v).normal.comap (adelic ρ S).subtype
  have : IsClosed (((M.factor v).incl.range.comap (adelic ρ S).subtype) : Set (adelic ρ S)) :=
    (factor_closed (M.factor v) (M.inclusion v) (M.projection v)).preimage continuous_subtype_val
  obtain ⟨U,cp,_⟩ := show InvertedAt (ρ.comp S.subtype) v from h
  have c := sublevel_compact ρ S U cp
  exact ⟨n,_,c,((h.subgroup part U).trivial c).le.trans bot_le⟩

namespace FiniteIsometries
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {v : HeightOneSpectrum (𝓞 F)} {U : OpenSubgroup (groups B d).H}
local notation "δ" => FiniteIsometries.diagonal B d
local notation "A" => adelic (δ) (B.stabilizer d)

set_option maxHeartbeats 1100000 in
theorem central_second (c : Integral B v) (inside : insideSecond c d)
    (norm : B.NormTheorem) (cp : IsCompact (U : Set (groups B d).H))
    (dense : DenseRange (δ)) (pair : DenseRange (diagonal B (firstTwo d)))
    (plane : CentralAway (δ) v) (smaller : CentralInSubgroup (δ) (B.stabilizer d) v) :
    let E := secondFactor c d inside
    Centrality (p (δ) U).ker (p (δ) U) E.incl.range ∧
    Centrality (subρ (δ) (B.stabilizer d) U).ker (subρ (δ) (B.stabilizer d) U)
      E.perp.incl.range := by
  intro E
  have eq : E.incl.range = ((groups B d).factor v).incl.range := (secondPlace c d).range
  have eqH : E.perp.incl.range = ((groups B d).factor v).incl.range.comap (A).subtype :=
    E.perp_range.trans (congrArg (Subgroup.comap (A).subtype) eq)
  constructor
  · rw [eq]
    have := perfect_at B d norm v
    exact plane.centrality _ _ _ cp dense (dense_commutator B d norm)
  have : Group.IsPerfect (GroupSp (Fin 2) (v.adicCompletion F)) := Sp.perfect
  apply CentralModulo.centrality _ _ E.perp (sublevel_compact _ _ _ cp) (diagonal_dense _ _)
    ((factors B d).stabilizer_commutator (standard B d) norm pair)
  · rw [eqH]
    exact (factor_closed _ ((groups B d).inclusion v) ((groups B d).projection v)).preimage
      continuous_subtype_val
  rw [eqH]
  exact smaller

end FiniteIsometries
end
end ACSP.Arithmetic
