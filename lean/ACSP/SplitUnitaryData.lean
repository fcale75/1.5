import ACSP.SplitFamily

/-! # The unitary restriction argument in the restricted product -/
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

set_option maxHeartbeats 950000 in
def data : UnitaryData (Q.splitFactors A)
    ((Q.chart A.x).auxiliary (h.right.central cp dense)) ℓ := by
  let S := insert A.x.prime (Set.range fun i => (A.v i).prime)
  have fin : S.Finite := (Set.finite_range _).insert _
  let _ : Finite S := fin.to_subtype
  let _ : Nonempty S := ⟨⟨A.x.prime,Set.mem_insert _ _⟩⟩
  exact {
    projection := (Q.matrices S).projection
    splitCt := fun i => (Q.split S (x := A.v i) (Or.inr ⟨i,rfl⟩)).continuous
    auxCt := (Q.split S (x := A.x) (Set.mem_insert _ _)).continuous
    split := fun z i => (h.first i).special z
    aux := h.right.special
    cohomology := h.coh }

set_option maxHeartbeats 1000000 in
def setup : UnitarySetup Y.diagonal U ℓ where
  t := A.t
  m := A.m
  n := A.n
  large := A.large
  ne := A.ne
  v := A.v
  w := A.w
  x := A.x
  S := Q.splitFactors A
  a := (Q.chart A.w).auxiliary (h.left.central cp dense)
  b := (Q.chart A.x).auxiliary (h.right.central cp dense)
  away i := (Q.chart (A.v i)).place.disjoint (Q.chart A.w).place
    (EmbeddingPrime.disjoint _ _ A.tm.ne)
  central i := by
    change Centrality _ _ (Q.chart (A.v i)).place.factor.incl.range
    rw [(Q.chart (A.v i)).place.range]
    exact (h.first i).central cp dense
  params := A.params
  unitary := h.data cp dense

end ComparisonAt

theorem UnitaryHypotheses.setups {Q : Y.LocalActions} (H : Q.UnitaryHypotheses U)
    (cp : IsCompact (U : Set M.H)) (dense : DenseRange Y.diagonal)
    (ℓ : ℕ) [Fact ℓ.Prime] : Nonempty (UnitarySetup Y.diagonal U ℓ) := by
  obtain ⟨_,_,h⟩ := H.choose ℓ 0
  exact ⟨h.setup cp dense⟩

end AmbientPlane.LocalActions
end
end ACSP.Arithmetic
