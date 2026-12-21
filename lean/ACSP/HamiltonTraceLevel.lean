import ACSP.TraceCharacters

/-! # The common level with the trace-dual lattices at every odd place -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

namespace HamiltonSplit

variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] {B : QuaternionModel F D} {d : I → Fˣ}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => FiniteIsometries.groups B d

attribute [local instance] OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous
  OddPlace.finite

def traceChoices (ha : B.a = -1) (hb : B.b = -1)
    (V : ∀ v : Pl, (2 : 𝓞 F) ∈ v.asIdeal → OpenSubgroup (FiniteIsometries.points B d v))
    (cp : ∀ v h, IsCompact (V v h : Set (FiniteIsometries.points B d v))) :
    Choices B d :=
  choices ha hb (OddPlace.idele F) V cp

namespace Choices
variable (S : Choices B d) (v : OddPlace F)

def rowAction : FiniteIsometries.points B d v.val ≃* GroupSp I (FieldAt v) :=
  (LocalIsometry.splitEquiv (B.localModel (algebraMap F (FieldAt v)))
    (localDiagonal d (algebraMap F (FieldAt v))) (S.split v).δ (S.split v).adj).symm

def tate : Set (Vec I (FieldAt v)) := scaledLattice (ringAt v) (S.scale v.val)

theorem stabilizer (g : FiniteIsometries.points B d v.val) :
    g ∈ S.localLevel v.val ↔ Set.MapsTo (act (S.rowAction v g)) (S.tate v) (S.tate v) := by
  rw [S.at_odd]
  obtain ⟨x,rfl⟩ := (S.place v).chart.surjective g
  have eq : S.rowAction v ((S.place v).chart x) = change (S.scale v.val) x :=
    (S.rowAction v).apply_symm_apply _
  rw [eq, tate, scaled_stabilizer]
  change (∀ i j, ((S.place v).chart.symm ((S.place v).chart x)).val i j ∈ ringAt v) ↔ _
  rw [ContinuousMulEquiv.symm_apply_apply]

end Choices

theorem trace_level (ha : B.a = -1) (hb : B.b = -1)
    (V : ∀ v : Pl, (2 : 𝓞 F) ∈ v.asIdeal → OpenSubgroup (FiniteIsometries.points B d v))
    (cp : ∀ v h, IsCompact (V v h : Set (FiniteIsometries.points B d v))) (v : OddPlace F) :
    let S := traceChoices ha hb V cp
    (∀ x : Vec I (FieldAt v),
      (∀ y ∈ S.tate v, v.localTrace (form x y) ∈ PadicInt.subring v.p) ↔ x ∈ S.tate v) ∧
    (∀ g, g ∈ S.localLevel v.val ↔ Set.MapsTo (act (S.rowAction v g)) (S.tate v) (S.tate v)) :=
  ⟨self_dual v.idele_dual,(traceChoices ha hb V cp).stabilizer v⟩

end HamiltonSplit
end
end ACSP.Arithmetic
