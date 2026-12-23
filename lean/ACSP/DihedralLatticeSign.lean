import ACSP.DihedralLatticeTorsion
import ACSP.DihedralRankOneSign

/-! # The character on the congruence kernel of the auxiliary group

Apply the rank-one calculation to the actual common level defined
by β. The bound on the abelianization concerns the auxiliary group
over the rationals. No such bound is required for the original group.
-/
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

omit [IsTopologicalRing X] [T2Space X] [CharZero D] in
theorem covariance (lift : ∀ g, Nonempty (θ.LiftOver (ρ g) (fun x => e
      (residueAction (S.matrix.mapMatrix (F.integralRep (inclusion A.S) g)) (e.symm x))))) :
    θ.CongruenceAction q (C.perm e) ρ where
  continuous := C.cont
  torsion x := C.locally_constant.comp (fun g : redB => e (g • e.symm x))
  lift g := by
    have h : ⇑(C.perm e (q (Levels.inclusion (Δ) g))) = fun x =>
        e (residueAction (S.matrix.mapMatrix (F.integralRep (inclusion A.S) g)) (e.symm x)) := by
      funext x
      obtain ⟨w,rfl⟩ := e.surjective x
      apply e.symm.injective
      rw [C.at_point,C.rational,AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply]
      rfl
    rw [h]
    exact lift g

variable [IsTopologicalGroup G] [T2Space G]
    {R N Z : Type} [Group R] [AddCommGroup N] [Module k N] [AddCommGroup Z]
    [Module k Z] {L : Evaluation k N Z} {E : Action L R} {s u : E.Δ}
    (P₀ : Plane E s u) {i : F.levelTwo (inclusion A.S) →* E.Δ}
    (k₀ : Type) [Field k₀] [Finite k₀] [Algebra k₀ k] [Algebra.IsAlgebraic k₀ k]
    [Group.FG E.Δ] [Group.FG (F.levelTwo (inclusion A.S))]
    [IsAlgClosed k] [NeZero (2 : k)] [FiniteDimensional k Y]

set_option maxHeartbeats 1000000 in
theorem sign (approx : C.fullAtPrime)
    (trace : IsogenyTrace E i (A.other F) ρ)
    (lift : ∀ g, Nonempty (θ.LiftOver (ρ g) (fun x => e
      (residueAction (S.matrix.mapMatrix (F.integralRep (inclusion A.S) g)) (e.symm x)))))
    (pair : ProductPairing θ e (Form.UnitPair.swap m))
    (deck : θ.Deck (kernel S.betaMatrix e) (trace.vector P₀))
    (dim : finrank k Y = A.p ^ (3+m))
    (bound : Nat.card (Kernel.Ab q.ker) ∣ 2) (κ : q.ker →* ℤˣ) (lc : IsLocallyConstant κ)
    (nontrivial : ∃ x, κ x = -1) (x : q.ker) :
    lin (P₀.completed k₀ (completedInclusion i x.val)) = ((κ x).val : k) := by
  have : Finite M := Finite.of_surjective e e.surjective
  have Y₀ := C.blocks e approx
  exact trace.rank_one_sign P₀ k₀ A.large S.betaMatrix S.determinant S.trace
    C.graph Y₀.axis (Y₀.compatible C.local_beta) (C.level Y₀)
    (C.covariance e lift) pair deck (by simpa using dim) bound κ lc nontrivial x

end LatticeAction
end AuxiliaryOrder
end
end ACSP.Hermitian.Orders
