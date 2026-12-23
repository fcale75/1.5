import ACSP.DihedralSingleFactor
import ACSP.HurwitzCompactSymplectic

/-! # Action on the p-torsion by reduction of the p-component -/
namespace ACSP.Hermitian.Orders
open Module Submodule
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D]

open Form.UnitPair.Frame NumberField IsDedekindDomain
variable {r : ℕ}
namespace AuxiliaryOrder
variable (A : AuxiliaryOrder D r)
open Matrix
open scoped Matrix.Module
variable {V : Type} [AddCommGroup V] [Module Dᵐᵒᵖ V]
    {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ} (F : P.Frame m)
local notation "J" => Fin 3 ⊕ Fin m
local notation "ι" => inclusion A.S

open ACSP.Arithmetic.Dihedral.RankOne
variable [Fact A.p.Prime]
open ACSP.Arithmetic.Dihedral
variable [CharZero D]
    {G X : Type} [Group G] [TopologicalSpace G] [Ring X]
    [TopologicalSpace X] [IsTopologicalRing X] [T2Space X]
local notation "blk" => Matrix (Fin 3 ⊕ Fin m) (Fin 3 ⊕ Fin m) (Matrix (Fin 2) (Fin 2) ℤ_[A.p])
local notation "Δ" => F.levelTwo (inclusion A.S)
namespace LatticeAction
variable {A F} {S : IntegralSplit A} {q : Levels.Hat (F.levelTwo (inclusion A.S)) →* G}
    (C : LatticeAction A F S q X)
open Form.UnitPair
local notation "y₀" => (Sum.inl (1 : Fin 3) : Fin 3 ⊕ Fin m)
variable {M : Type} [AddCommGroup M]
    (e : ((Fin 3 ⊕ Fin m) → Fin 2 → ZMod A.p) ≃+ M)
local notation "W" => ((Fin 3 ⊕ Fin m) → Fin 2 → ZMod A.p)
local notation "redB" => Matrix (Fin 3 ⊕ Fin m) (Fin 3 ⊕ Fin m)
  (Matrix (Fin 2) (Fin 2) (ZMod A.p))

def residue : G →* redB where
  toFun g := PadicInt.toZMod.mapMatrix.mapMatrix (C.mat g).2
  map_one' := by rw [map_one,Prod.snd_one,map_one]
  map_mul' g h := by rw [map_mul,Prod.snd_mul,map_mul]

omit [CharZero D] [T2Space X] [IsTopologicalRing X] in
theorem locally_constant : IsLocallyConstant C.residue := by
  have : DiscreteTopology (redB) := inferInstanceAs
    (DiscreteTopology ((J) → (J) → Fin 2 → Fin 2 → ZMod A.p))
  apply (IsLocallyConstant.iff_continuous _).mpr
  apply continuous_matrix
  intro i j
  apply continuous_matrix
  intro l n
  exact (Hurwitz.Integral.continuous_residue A.p).comp
    (((C.continuous.snd).matrix_elem i j).matrix_elem l n)

def perm : G →* Equiv.Perm M where
  toFun g := {
    toFun := fun x => e (C.residue g • e.symm x)
    invFun := fun x => e (C.residue g⁻¹ • e.symm x)
    left_inv := by
      intro x
      dsimp only
      rw [AddEquiv.symm_apply_apply,← mul_smul,← map_mul,inv_mul_cancel,map_one,
        one_smul,AddEquiv.apply_symm_apply]
    right_inv := by
      intro x
      dsimp only
      rw [AddEquiv.symm_apply_apply,← mul_smul,← map_mul,mul_inv_cancel,map_one,
        one_smul,AddEquiv.apply_symm_apply] }
  map_one' := by
    apply Equiv.ext
    intro x
    change e (C.residue 1 • e.symm x) = x
    rw [map_one,one_smul,AddEquiv.apply_symm_apply]
  map_mul' := by
    intro g h
    apply Equiv.ext
    intro x
    change e (C.residue (g*h) • e.symm x) =
      e (C.residue g • e.symm (e (C.residue h • e.symm x)))
    rw [AddEquiv.symm_apply_apply,map_mul,mul_smul]

omit [CharZero D] [T2Space X] [IsTopologicalRing X] in
theorem at_point (g : G) (w : W) :
    e.symm (C.perm e g (e w)) = residueAction (C.mat g).2 w := by
  change e.symm (e (C.residue g • e.symm (e w))) = _
  rw [AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply]
  rfl

omit [CharZero D] [T2Space X] [IsTopologicalRing X] in
theorem blocks (h : C.fullAtPrime) : LocalBlocks C.mat (C.perm e) e y₀ :=
  ⟨C.inj,C.block_mem h,C.at_point e⟩

end LatticeAction
end AuxiliaryOrder
end
end ACSP.Hermitian.Orders
