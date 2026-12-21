import ACSP.CurveRowLattice

/-! # Tate coordinates from local evaluations and the torsion bound -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter Inversion Sp
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
variable {F I J : Type} [Field F] [NumberField F] [Fintype I] [Fintype J]
open HamiltonCurve
open scoped Classical
variable {k : Type} [Field k] [CharP k 2]

namespace OddFamily
variable (u : ∀ v : OddPlace F, I ⊕ I → (FieldAt v)ˣ)
    (v : OddPlace F)
local notation "Kᵥ" => FieldAt v


def undo : OddVectors F I ≃+ OddVectors F I :=
  DFinsupp.mapRange.addEquiv (unscale u)

variable (A : OddFamily F I (I × J → Points k)) (b : Basis J ℚ F)
    (H : TorsionBound k)
    (unit : ∀ᶠ t in cofinite, ∀ i,
      (u t i).val ∈ ringAt t ∧ (u t i).inv ∈ ringAt t)

def power : TatePower F I k (I × J) where
  q := A.point.comp (undo u).toAddMonoidHom
  old := lattice u
  ker x := A.kernel (undo u x)
  cp := compact u
  op := isOpen_lattice u
  almost := unit.mono fun t h => lattice_eq u t h
  onto n hn x hx := by
    obtain ⟨y,hy⟩ := H.onto_of_standard b A.point A.kernel ⟨n,hn⟩ x hx
    refine ⟨(undo u).symm y,?_⟩
    change A.point (undo u ((undo u).symm y)) = _
    rwa [AddEquiv.apply_symm_apply]
  finite n hn := H.finite_power _ ⟨n,hn⟩

theorem evaluate (y : Vec I Kᵥ) :
    (power u A b H unit).q (DFinsupp.single v y) = A.localPoint v (unscale u v y) := by
  change A.point (DFinsupp.mapRange (fun t => unscale u t)
    (fun t => map_zero (unscale u t)) (DFinsupp.single v y)) = _
  rw [DFinsupp.mapRange_single,A.single]

end OddFamily

end
end ACSP.Arithmetic.HamiltonSplit

