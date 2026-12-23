import ACSP.DihedralOddTheta
import ACSP.DihedralLinearCompletion
import ACSP.ThetaScalar

/-! # The congruence kernel acts by scalars on the auxiliary cohomology -/
namespace ACSP.Arithmetic.Dihedral
open Levels Inversion
noncomputable section
variable {k V Γ : Type} [Field k] [AddCommGroup V] [Module k V] [Group Γ]
variable {p : ℕ} {T M : Type} [Group T] [AddCommGroup M]
namespace OddTheta
variable (D : OddTheta p k V T M) [IsAlgClosed k]

/-- Irreducibility is applied to the full theta group. -/
def Irreducible : Prop :=
  ∀ U : Submodule k V, U ≠ ⊥ → (∀ t : T, ∀ v ∈ U, D.θ t v ∈ U) → U = ⊤

theorem schur [FiniteDimensional k V] (irr : D.Irreducible) (g : V ≃ₗ[k] V)
    (comm : ∀ m v, g (D.W m v) = D.W m (g v)) :
    ∃ a : k, ∀ v, g v = a • v := by
  let R : IrreducibleOperators k V :=
    { finite := inferInstance
      operators := Set.range fun t => (D.θ t).toLinearMap
      irreducible := fun U ne h => irr U ne fun t => h _ ⟨t,rfl⟩ }
  apply R.scalar g.toLinearMap
  rintro _ ⟨t,rfl⟩
  apply LinearMap.ext
  intro v
  change g (D.θ t v) = D.θ t (g v)
  obtain ⟨a,ha⟩ := D.E.compare (x := t) (y := D.lift (D.E.q t).toAdd)
    (by rw [D.over]; rfl)
  rw [ha,map_mul,LinearEquiv.mul_apply,LinearEquiv.mul_apply,D.scalar,D.scalar,map_smul]
  exact congrArg (fun z : V => a.val • z) (comm _ v)

variable {G : Type} [Group G] [TopologicalSpace G]
    (q : Hat Γ →* G) (π : G →* Equiv.Perm M)
    (ρ : Γ →* V ≃ₗ[k] V) (σ : Hat Γ →* V ≃ₗ[k] V)

structure CongruenceAction (D : OddTheta p k V T M) (q : Hat Γ →* G)
    (π : G →* Equiv.Perm M) (ρ : Γ →* V ≃ₗ[k] V) : Prop where
  continuous : Continuous q
  torsion : ∀ m, IsLocallyConstant (fun y => π y m)
  lift : ∀ g, Nonempty (D.LiftOver (ρ g) (π (q (inclusion Γ g))))

variable {D q π ρ}

theorem CongruenceAction.completed (H : D.CongruenceAction q π ρ)
    (lc : IsLocallyConstant σ) (rat : ∀ x, σ (inclusion Γ x) = ρ x)
    (x : Hat Γ) (m : M) (v : V) :
    σ x (D.W m v) = D.W (π (q x) m) (σ x v) := by
  have open₁ := lc.isOpen_fiber (σ x)
  have open₂ := ((H.torsion m).comp_continuous H.continuous).isOpen_fiber (π (q x) m)
  obtain ⟨g,e,f⟩ := (inclusion_dense Γ).exists_mem_open (open₁.inter open₂) ⟨x,rfl,rfl⟩
  change σ (inclusion Γ g) = σ x at e
  change π (q (inclusion Γ g)) m = π (q x) m at f
  rw [← e,← f,rat]
  exact D.transport (H.lift g).some m v

theorem CongruenceAction.scalar [FiniteDimensional k V] (H : D.CongruenceAction q π ρ)
    (irr : D.Irreducible) (lc : IsLocallyConstant σ) (rat : ∀ x, σ (inclusion Γ x) = ρ x)
    (x : Hat Γ) (hx : x ∈ q.ker) : ∃ a : k, ∀ v, σ x v = a • v := by
  apply D.schur irr
  intro m v
  rw [H.completed σ lc rat,MonoidHom.mem_ker.mp hx,map_one]
  rfl

end OddTheta
end
end ACSP.Arithmetic.Dihedral
