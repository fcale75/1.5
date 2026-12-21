import ACSP.SplitUnitaryData

/-!
# Simultaneous projection at the two testing places

At the second place the coefficient field can be any completion.
Only the first and the auxiliary places use the quadratic subfield.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {t m n ℓ : ℕ} [Fact t.Prime] [Fact m.Prime] [Fact n.Prime] [Fact ℓ.Prime]
    {L M : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {Y : AmbientPlane B d M} {U : OpenSubgroup M.H}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

namespace AmbientPlane.LocalActions

namespace ComparisonAt
variable {Q : Y.LocalActions} {A : AuxiliaryPrimes B ℓ}
    (h : Q.ComparisonAt U A)
    (cp : IsCompact (U : Set M.H)) (dense : DenseRange Y.diagonal)

variable {P : Type} [NontriviallyNormedField P]

set_option maxHeartbeats 1200000 in
def position (v : M.Place (GroupSp (Fin 3) P)) (away : v.v ≠ A.w.prime) :
    TwoPrimePosition (h.setup cp dense) v.factor := by
  let S := insert v.v (insert A.x.prime (Set.range fun i => (A.v i).prime))
  have fin : S.Finite := ((Set.finite_range _).insert _).insert _
  let _ : Finite S := fin.to_subtype
  let _ : Nonempty S := ⟨⟨v.v,Set.mem_insert _ _⟩⟩
  let Z := Q.matrices S
  have mem (s : Pl) (hs : s ∈ S) : s ∈ Set.range Z.index := ⟨(⟨s,hs⟩ : S),rfl⟩
  refine {
    inside := h.right.coordinate
    away := v.disjoint (Q.chart A.w).place away
    projection := fun _ => Z.projection
    first := fun i => Z.split_kernel (Q.chart (A.v i)) (mem _ (Or.inr (Or.inr ⟨i,rfl⟩)))
    second := ?_
    aux := fun _ => Z.part_kernel (Q.chart A.x) (mem _ (Or.inr (Set.mem_insert _ _))) }
  intro _ g hg
  change v.chart.symm ((M.factor v.v).proj g) = 1
  rw [MonoidHom.mem_ker.mp (Z.kernel (mem _ (Set.mem_insert _ _)) hg),map_one]

end ComparisonAt

end AmbientPlane.LocalActions
end
end ACSP.Arithmetic
