import ACSP.UnitarySetup
import ACSP.Perpendicular

/-!
# The direct factor of the coordinate subgroup at a second place

The chosen quadratic subfield may be inert here. Only the ordinary
symplectic coordinates of the plane are used. The subgroup fixing
the last vector is the copy of Sp₄ on the first two pairs.
-/
namespace ACSP.Arithmetic
open Topology Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision Kernel Picard
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {F D G : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TotallyDisconnectedSpace G] [T2Space G]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {ρ : (B.hermitian d).group →* G}
    {U : OpenSubgroup G} {ℓ : ℕ} [Fact ℓ.Prime]

variable {P : Type} [NontriviallyNormedField P] [CharZero P]

structure SecondPlace (ρ : (B.hermitian d).group →* G) (P : Type)
    [NontriviallyNormedField P] extends Factor (GroupSp (Fin 3) P) G where
  emb : IsEmbedding incl
  partCt : Continuous toFactor.part
  atRat : ∀ g ∈ B.stabilizer d, proj (ρ g) ∈ (extendPair 2 P).range
  inside : (extendPair 2 P).range.map incl ≤ adelic ρ (B.stabilizer d)

namespace SecondPlace
variable (E : SecondPlace ρ P)

def perp : Factor (GroupSp (Fin 2) P) (adelic ρ (B.stabilizer d)) :=
  E.toFactor.restrict (MonoidHom.ofInjective (embedding_extendPair (n := 2) (P := P)).injective)
    E.inside (E.toFactor.project_closure ρ (B.stabilizer d) E.emb E.partCt
      closed_extendPair E.atRat)

omit [T2Space G] [TotallyDisconnectedSpace G] [NumberField F] [CharZero P] in
theorem at_perp (g : GroupSp (Fin 2) P) :
    (E.perp.incl g).val = E.incl (extendPair 2 P g) := rfl

end SecondPlace
end
end ACSP.Arithmetic
