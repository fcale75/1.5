import ACSP.DihedralTorsionColumn
import ACSP.DihedralIntegralSplit
import ACSP.DihedralProductComplement

/-! # Choosing a basis of the elliptic p-torsion for the specified splitting -/
namespace ACSP.Hermitian.Orders.AuxiliaryOrder.IntegralSplit
open Matrix Arithmetic.Dihedral.RankOne
open scoped Matrix.Module
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D] {r : ℕ} {A : AuxiliaryOrder D r}
    [Fact A.p.Prime] (S : IntegralSplit A) {E : Type} [AddCommGroup E] [Module A.S E]
local notation "vec" => (Fin 2 → ZMod A.p)
local notation "red" => (RingHom.mapMatrix (m := Fin 2) (PadicInt.toZMod (p := A.p)))

structure TorsionBasis (E : Type) [AddCommGroup E] [Module A.S E] where
  f : vec ≃+ E
  act : ∀ a x, f ((red) (S.matrix a) *ᵥ x) = a • f x

theorem torsion_basis (kill : ∀ x : E, A.p • x = 0) (card : Nat.card E = A.p^2) :
    Nonempty (S.TorsionBasis E) := by
  let q := (red).comp S.matrix
  let f := Module.toAddMonoidEnd A.S E
  have le : RingHom.ker q ≤ RingHom.ker f := by
    intro z hz
    obtain ⟨y,rfl⟩ := S.divisible z (RingHom.mem_ker.mp hz)
    apply RingHom.mem_ker.mpr
    apply AddMonoidHom.ext
    intro t
    change (A.p • y) • t = 0
    rw [nsmul_eq_mul,mul_smul,Nat.cast_smul_eq_nsmul]
    exact kill _
  obtain ⟨s,hs⟩ := Function.surjective_iff_hasRightInverse.mp S.onto
  let ρ := q.liftOfRightInverse s hs ⟨f,le⟩
  obtain ⟨e,h⟩ := column_module ρ card
  refine ⟨e,fun a x => ?_⟩
  have eq : ρ (q a) = f a := q.liftOfRightInverse_comp_apply s hs ⟨f,le⟩ a
  exact (h (q a) x).trans (DFunLike.congr_fun eq (e x))

namespace TorsionBasis
variable {S} (b : S.TorsionBasis E) {I : Type}

def power (I : Type) : (I → vec) ≃+ (I → E) :=
  AddEquiv.piCongrRight fun _ => b.f

theorem kernel_points (x : I → E) :
    x ∈ kernel S.betaMatrix (b.power I) ↔ A.b • x = 0 := by
  change (∀ i, (red) (S.matrix A.b) *ᵥ b.f.symm (x i) = 0) ↔ _
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [← b.f.injective.eq_iff,b.act,b.f.apply_symm_apply,map_zero]
  rfl

variable [Fintype I] [DecidableEq I]

theorem matrix_action (g : Matrix I I A.S) (x : I → vec) :
    b.power I (residueAction (S.matrix.mapMatrix g) x) = g • b.power I x := by
  funext i
  change b.f (∑ j, (red) (S.matrix (g i j)) *ᵥ x j) = _
  rw [map_sum]
  simp only [b.act]
  rfl

end TorsionBasis
end
end ACSP.Hermitian.Orders.AuxiliaryOrder.IntegralSplit
