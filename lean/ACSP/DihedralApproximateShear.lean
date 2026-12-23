import ACSP.DihedralPairingCriterion
import ACSP.DihedralLatticeSign

/-! # Every transvection on the torsion comes from an element of the arithmetic lattice -/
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
open Inversion Arithmetic.Principal
variable {k Y T : Type} [Field k] [AddCommGroup Y] [Module k Y] [Group T]
    {θ : OddTheta A.p k Y T M} {ρ : F.levelTwo (inclusion A.S) →* Y ≃ₗ[k] Y}


omit [CharZero D] [IsTopologicalRing X] [T2Space X] in
theorem residue_surjective (g : G) :
    ∃ a : Δ, C.residue (q (Levels.inclusion (Δ) a)) = C.residue g := by
  obtain ⟨x,rfl⟩ := C.onto g
  have h := (C.locally_constant.comp_continuous C.cont).isOpen_fiber (C.residue (q x))
  exact (Levels.inclusion_dense (Δ)).exists_mem_open h ⟨x,rfl⟩

omit [CharZero D] [IsTopologicalRing X] [T2Space X] in
theorem lifts_transvections (full : C.fullAtPrime)
    (lift : ∀ g, Nonempty (θ.LiftOver (ρ g) (fun x => e
      (residueAction (S.matrix.mapMatrix (F.integralRep (inclusion A.S) g)) (e.symm x))))) :
    LiftsTransvections (swap m) θ e := by
  intro z
  have invol : Function.Involutive (swap m) := by intro i; simp [Form.UnitPair.swap]
  obtain ⟨X₀,unit,rule⟩ := lift_transvection (swap m) invol z
  obtain ⟨g,hg⟩ := full X₀ unit
  obtain ⟨a,ha⟩ := C.residue_surjective g
  refine ⟨ρ a,?_⟩
  have eq : ⇑(C.perm e (q (Levels.inclusion (Δ) a))) =
      fun t => e (e.symm t + pairing (swap m) z (e.symm t) • z) := by
    funext t
    change e (C.residue (q (Levels.inclusion (Δ) a)) • e.symm t) = _
    rw [ha,← rule]
    apply congrArg e
    change residueAction (C.mat g).2 (e.symm t) = _
    rw [hg]
  rw [← eq]
  exact (C.covariance e lift).lift a

omit [CharZero D] [IsTopologicalRing X] [T2Space X] in
theorem product_pairing [IsAlgClosed k] [Nontrivial Y]
    (full : C.fullAtPrime) (lift : ∀ g, Nonempty (θ.LiftOver (ρ g) (fun x => e
      (residueAction (S.matrix.mapMatrix (F.integralRep (inclusion A.S) g)) (e.symm x))))) (perfect : θ.PerfectPairing) :
    ProductPairing θ e (swap m) :=
  pairing_of_transvections _ _ _ perfect (C.lifts_transvections e full lift)

end LatticeAction
end AuxiliaryOrder
end
end ACSP.Hermitian.Orders
