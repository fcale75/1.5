import ACSP.StabilizerFiniteImages

/-! # Finite orbits after inversion for the stabilizer of the last vector -/
namespace ACSP.Arithmetic
open Topology Kernel Detection
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {R G L : Type} [Group R] [Group G] [Group L] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]

open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain Sp HamiltonSplit
variable {ι : Type} {M : LocalGroups ι}

def FiniteOrbitsInSubgroup (ρ : R →* M.H) (S : Subgroup R) (v : ι) : Prop :=
  FiniteOrbitsModulo (diagonal ρ S) ((M.factor v).incl.range.comap (adelic ρ S).subtype)

def FiniteAbInSubgroup (ρ : R →* M.H) (S : Subgroup R) (v : ι) : Prop :=
  FiniteAbModulo (diagonal ρ S) ((M.factor v).incl.range.comap (adelic ρ S).subtype)

namespace FiniteIsometries
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {v : HeightOneSpectrum (𝓞 F)} {U : OpenSubgroup (groups B d).H}
local notation "δ" => FiniteIsometries.diagonal B d
local notation "A" => adelic (δ) (B.stabilizer d)


theorem stabilizer_orbits (norm : B.NormTheorem) (pair : DenseRange (diagonal B (firstTwo d)))
    (smaller : FiniteAbInSubgroup (δ) (B.stabilizer d) v) :
    FiniteOrbitsInSubgroup (δ) (B.stabilizer d) v :=
  FiniteAbModulo.orbits ((factors B d).stabilizer_no_finite_image (standard B d) norm pair)
    (diagonal_dense _ _)
    ((factor_closed _ ((groups B d).inclusion v) ((groups B d).projection v)).preimage
      continuous_subtype_val) smaller

set_option maxHeartbeats 1100000 in
theorem orbit_second (c : Integral B v) (inside : insideSecond c d)
    (norm : B.NormTheorem) (cp : IsCompact (U : Set (groups B d).H))
    (dense : DenseRange (δ)) (pair : DenseRange (diagonal B (firstTwo d)))
    (plane : AbelianAway (δ) v) (smaller : FiniteOrbitsInSubgroup (δ) (B.stabilizer d) v) :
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
    exact plane.centrality U cp dense (dense_commutator B d norm)
  have : Group.IsPerfect (GroupSp (Fin 2) (v.adicCompletion F)) := Sp.perfect
  have cl : IsClosed (E.perp.incl.range : Set (A)) := by
    rw [eqH]
    exact (factor_closed _ ((groups B d).inclusion v) ((groups B d).projection v)).preimage
      continuous_subtype_val
  have orb : FiniteOrbitsModulo (Arithmetic.diagonal (δ) (B.stabilizer d)) E.perp.incl.range := by
    rw [eqH]
    exact smaller
  exact FiniteOrbitsModulo.centrality
    ((factors B d).stabilizer_no_finite_image (standard B d) norm pair) _ E.perp
    (sublevel_compact _ _ _ cp) (diagonal_dense _ _)
    ((factors B d).stabilizer_commutator (standard B d) norm pair) cl orb

end FiniteIsometries
end
end ACSP.Arithmetic

