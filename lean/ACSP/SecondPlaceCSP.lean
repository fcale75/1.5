import ACSP.SecondPlace
import ACSP.CentralAfterInverting
import ACSP.ShearFixed

/-!
# Inverting a second place for the plane and the stabilizer

In the closure of the stabilizer, the factor at this place is the
inverse image of the ambient local factor. Thus the two congruence
subgroup hypotheses can be stated independently of the chosen chart.
-/
namespace ACSP.Arithmetic
open Topology Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision Kernel Picard
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {F D G : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TotallyDisconnectedSpace G] [T2Space G]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {ρ : (B.hermitian d).group →* G}
    {U : OpenSubgroup G} {P : Type} [NontriviallyNormedField P] [CharZero P]

def stabilizerCSP (ρ : (B.hermitian d).group →* G) (U : OpenSubgroup G) (H : Subgroup G) : Prop :=
  InvertedCSP (diagonal ρ (B.stabilizer d)) (H.comap (adelic ρ (B.stabilizer d)).subtype)
    (sublevel ρ (B.stabilizer d) U)

namespace SecondPlace
variable (E : SecondPlace ρ P)

omit [T2Space G] [TotallyDisconnectedSpace G] [CharZero P] in
theorem perp_range :
    E.perp.incl.range = E.incl.range.comap (adelic ρ (B.stabilizer d)).subtype := by
  ext x
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨_,(E.at_perp g).symm⟩
  rintro ⟨g,hg⟩
  change E.incl g = x.val at hg
  have h := E.toFactor.project_closure ρ (B.stabilizer d) E.emb E.partCt
    closed_extendPair E.atRat x
  rw [← hg,E.toFactor.left] at h
  obtain ⟨s,rfl⟩ := h
  exact ⟨s,Subtype.ext ((E.at_perp s).trans hg)⟩

theorem central (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (inv : InvertedCSP ρ E.incl.range U) :
    Centrality (p ρ U).ker (p ρ U) E.incl.range := by
  have : Group.IsPerfect (GroupSp (Fin 3) P) := Sp.perfect
  exact central_after_inverting ρ U E.toFactor cp dense inv

theorem centralH (cp : IsCompact (U : Set G)) (inv : stabilizerCSP ρ U E.incl.range) :
    Centrality (subρ ρ (B.stabilizer d) U).ker
      (subρ ρ (B.stabilizer d) U) E.perp.incl.range := by
  have : Group.IsPerfect (GroupSp (Fin 2) P) := Sp.perfect
  apply central_after_inverting _ _ E.perp (sublevel_compact _ _ _ cp) (diagonal_dense _ _)
  rw [E.perp_range]
  exact inv

end SecondPlace
end
end ACSP.Arithmetic
