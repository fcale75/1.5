import ACSP.PlaneChart
import ACSP.CompletedAxis

/-!
# The split factors from the two local quaternionic actions

At every place the local norm is given by multiplication with the
quaternionic conjugate. The norm-one group acts on the last coordinate.
There are no separate choices of symplectic or matrix identifications.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D K A : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Field K] [NormedDivisionRing A] [StarRing A] [Algebra K A]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {r : Ramified B K A}
    {t m n ℓ : ℕ} [Fact t.Prime] [Fact m.Prime] [Fact n.Prime] [Fact ℓ.Prime]
    {L M : LocalGroups (HeightOneSpectrum (𝓞 F))}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation

namespace PlaneCoordinates
variable {Y : AmbientPlane B d M} {P : LocalGroups.LocalNorms (F := F) L}
    {C : PlaneCoordinates r Y P} {Q : Y.LocalActions}

structure MultiplicativeGroups (C : PlaneCoordinates r Y P) (Q : Y.LocalActions) where
  model : ∀ v, L.G v ≃ₜ* (B.completed v)ˣ
  norm : ∀ v g, algebraMap (v.adicCompletion F) (B.completed v) (P.norms.n v g).val =
    (model v g).val * star (model v g).val
  action : ∀ v (u : unitary (B.completed v)) (g : (P.norms.n v).ker),
    model v g.val = Unitary.toUnits u →
    Q.model v (C.axis.a v g) =
      (B.localModel (algebraMap F (v.adicCompletion F))).axis
        (localDiagonal d (algebraMap F (v.adicCompletion F))) 2 u

namespace MultiplicativeGroups
variable (J : C.MultiplicativeGroups Q) (x : Place B ℚ_[t])

def matrix : GL (Fin 2) ℚ_[t] ≃ₜ* L.G x.prime :=
  (x.completedUnits d).symm.trans (J.model x.prime).symm

theorem eq (g : GL (Fin 2) ℚ_[t]) :
    x.completedUnits d (J.model x.prime (J.matrix x g)) = g := by
  change x.completedUnits d (J.model x.prime ((J.model x.prime).symm
    ((x.completedUnits d).symm g))) = g
  rw [ContinuousMulEquiv.apply_symm_apply,ContinuousMulEquiv.apply_symm_apply]

theorem det (g : GL (Fin 2) ℚ_[t]) :
    (P.norms.n _ (J.matrix x g)).val = x.field.symm g.val.det := by
  have h := x.det_of_norm d _ _ (J.norm x.prime (J.matrix x g))
  rwa [J.eq] at h

theorem axis (g : SpecialLinearGroup (Fin 2) ℚ_[t])
    (h : P.norms.n _ (J.matrix x (SpecialLinearGroup.toGL g)) = 1) :
    C.axis.a _ ⟨J.matrix x (SpecialLinearGroup.toGL g),h⟩ = (Q.chart x).e (x.axisSL d g) := by
  obtain ⟨u,rfl⟩ := (x.completedLine d).surjective g
  apply (Q.model x.prime).injective
  refine (J.action x.prime u _ ?_).trans ((x.completed_axis d u).symm.trans
    (Q.symplectic_apply x _).symm)
  apply (x.completedUnits d).injective
  exact (J.eq x _).trans (x.completedUnits_unitary d u).symm

def splitLine : C.SplitLine x where
  ambient := Q.chart x
  matrix := J.matrix x
  det := J.det x
  action := J.axis x

end MultiplicativeGroups
end PlaneCoordinates
end
end ACSP.Arithmetic
