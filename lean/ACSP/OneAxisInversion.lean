import ACSP.TwoAxisOrbits
import ACSP.IndefiniteStrong
import ACSP.RankAtTwoPlaces
import ACSP.AxisCenter

/-! # A single positive vector suffices for the abelianized kernel -/
namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel Topology NumberField IsDedekindDomain OddDivision Sp
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation
noncomputable section
variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] [Nontrivial I] (B : QuaternionModel F D)
    (d : I → Fˣ) (norm : B.NormTheorem)
local notation "Pl" => HeightOneSpectrum (𝓞 F)


variable [CharZero D] {σ : F →+* ℝ} {i j : I}

include norm in
theorem vector_abelian (neg : σ (d i).val < 0) (pos : 0 < σ (d j).val) (v : Pl)
    (orb : OpenOrbitAway (diagonal B d) v (B.vectorFixer d j)) :
    AbelianAway (diagonal B d) v := by
  have ne : j ≠ i := by rintro rfl; exact lt_asymm neg pos
  let u : unitary D := ⟨-1,by simp [unitary]⟩
  have nu : u ≠ 1 := by
    intro h
    have eq : (-1 : D) = 1 := congrArg Subtype.val h
    norm_num at eq
  exact orb.abelian _ _ _ (strong_indefinite (d:=d) (i:=i) (j:=j) norm neg pos).dense
    (perfect_at B d norm) (local_normal B d norm) (B.axis d j u)
    (fun g hg => (B.axis_commute d j u g hg).symm)
    (local_noncentral B d (B.axis_noncentral d ne nu))

end
end ACSP.Arithmetic.FiniteIsometries
