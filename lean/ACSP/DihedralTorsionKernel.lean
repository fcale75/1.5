import ACSP.DihedralKernelCoordinates

/-! # The kernel and degree on products from the elliptic p-torsion alone -/
namespace ACSP.Hermitian.Orders.AuxiliaryOrder.IntegralSplit
open Matrix Arithmetic.Dihedral.RankOne
open scoped Matrix.Module
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D] {r : ℕ} {A : AuxiliaryOrder D r}
    [Fact A.p.Prime] (S : IntegralSplit A) {E : Type} [AddCommGroup E] [Module A.S E]
local notation "vec" => (Fin 2 → ZMod A.p)
local notation "red" => (RingHom.mapMatrix (m := Fin 2) (PadicInt.toZMod (p := A.p)))

def betaKernel (A : AuxiliaryOrder D r) (I E : Type) [AddCommGroup E] [Module A.S E] :
    AddSubgroup (I → E) :=
  (Module.toAddMonoidEnd A.S (I → E) A.b).ker

namespace TorsionBasis
variable {S} (b : S.TorsionBasis E) (I : Type)

theorem beta_kernel : kernel S.betaMatrix (b.power I) = betaKernel A I E := by
  apply AddSubgroup.ext
  exact b.kernel_points

end TorsionBasis

include S in
theorem beta_card (I : Type) [Fintype I] (kill : ∀ x : E, A.p • x = 0)
    (card : Nat.card E = A.p^2) :
    Nat.card (betaKernel A I E) = A.p ^ Fintype.card I := by
  obtain ⟨b⟩ := S.torsion_basis kill card
  obtain ⟨d⟩ := two_bases A.large S.betaMatrix S.determinant S.trace
  rw [← b.beta_kernel I]
  exact d.kernel_card _

variable {V : Type} [AddCommGroup V] [Module Dᵐᵒᵖ V] {H : Form Dᵐᵒᵖ V}
    {P : H.UnitPair} {m : ℕ} (F : P.Frame m)
local notation "J" => Fin 3 ⊕ Fin m
open Arithmetic.Dihedral
variable {k Y T : Type} [Field k] [AddCommGroup Y] [Module k Y] [Group T]
    {θ : OddTheta A.p k Y T ((Fin 3 ⊕ Fin m) → E)}
    {ρ : F.levelTwo (inclusion A.S) →* Y ≃ₗ[k] Y}

theorem convert_lifts (b : S.TorsionBasis E)
    (lift : ∀ g, Nonempty (θ.LiftOver (ρ g) (F.productAction (inclusion A.S) E g))) :
    ∀ g, Nonempty (θ.LiftOver (ρ g) (fun x => b.power (J)
      (residueAction (S.matrix.mapMatrix (F.integralRep (inclusion A.S) g))
        ((b.power (J)).symm x)))) := by
  intro g
  simp only [b.matrix_action,AddEquiv.apply_symm_apply]
  exact lift g

end
end ACSP.Hermitian.Orders.AuxiliaryOrder.IntegralSplit
