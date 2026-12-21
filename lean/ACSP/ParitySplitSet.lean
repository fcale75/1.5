import ACSP.ParityRegular

/-! # Simultaneous character prescription at any finite set of splitting primes -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

open TwoLines FiniteIdeles

namespace AtOdd
variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ) (β : Dˣ)
    {W Z : Submodule (Coeff 2) (P.norms.ν.ker → Coeff 2)}
    {A : Set (HeightOneSpectrum (𝓞 F))}

variable (R : ReductionAtTwo B r) (C : FiniteIdeles.Reciprocity F)
    {ε : TwoLines.Quadratic (Galois F)}
    (c : Integral B v) (reg : ∀ q : A, RegularAt J d β W q.val)


set_option maxHeartbeats 1100000 in
def splitSet (ne : v ≠ r) (spare : v ∉ A) (away : r ∉ A)
    (hp : ∀ q : A, q.val.asIdeal.absNorm.Prime)
    (root : RootCharacter ε (radicand B (r.asIdeal.inertiaDeg ℤ) β))
    (triv : ∀ q ∈ A, ∀ g, ε (C.decomposition q g) = 1) :
    Balls.SplitSet (R.withSigns J) (supported P (insert v A)) (places J d β reg)
      W (twistBy J β) (r.asIdeal.inertiaDeg ℤ) where
  matrices := matrices J d β reg
  comm l n h := lines_commute J d (reg l).reg.2.some (reg n).reg.2.some
    (fun e => h (Subtype.ext e))
  inside l := supported_line J d (reg l).reg.2.some (Set.mem_insert_of_mem _ l.property)
  central := supported_commutes J R (by
    rintro (e|h)
    · exact ne e.symm
    exact away h)
  pres := supported_twist J β
  sph l := (reg l).sph _
  prime l := prime J d (reg l).reg.2.some (reg l).reg.1 (hp l)
  units l := units J d (reg l).reg.2.some (reg l).reg.1
  zero l := zero J d (reg l).reg.2.some (reg l).reg.1
  odd l := two l.val (reg l).reg.1
  sign l := R.minusId_mem J d (reg l).reg.2.some
  split l := split J d (reg l).reg.2.some (reg l).reg.1 β ((reg l).int _) _ C root
    (triv _ l.property)
  H := SL Kᵥ
  group := inferInstance
  i := secondLine c d J
  strong := strong_second J d c
  spare := supported_line J d c (Set.mem_insert v A)
  other l := lines_commute J d (reg l).reg.2.some c
    (fun e => spare (e ▸ l.property))

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

