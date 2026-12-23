import ACSP.DihedralThetaKernel
import ACSP.DihedralTracePullback

/-! # Comparison of the scalar and the conjugated character on the kernel -/
namespace ACSP.Arithmetic.Dihedral
open Levels Inversion
noncomputable section
open Principal
variable {k V Γ : Type} [Field k] [AddCommGroup V] [Module k V] [Group Γ]
variable {R N Z : Type} [Group R] [AddCommGroup N] [Module k N] [AddCommGroup Z]
    [Module k Z] {L : Evaluation k N Z} {A : Action L R} {s u : A.Δ}
    (P : Plane A s u)
    {J : Subgroup Γ} {b : J →* Γ} {ρ : Γ →* V ≃ₗ[k] V} {i : Γ →* A.Δ}
variable (F : Type) [Field F] [Finite F] [Algebra F k] [Algebra.IsAlgebraic F k]
    [Group.FG A.Δ]
variable {p : ℕ} {T M : Type} [Group T] [AddCommGroup M]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {q : Hat Γ →* G} {π : G →* Equiv.Perm M} {D : OddTheta p k V T M}
    {σ : Hat Γ →* V ≃ₗ[k] V}
namespace IsogenyTrace
variable (H : IsogenyTrace A i b ρ)

include H
omit [IsTopologicalGroup G] [T2Space G] in
theorem scalar_compare [IsAlgClosed k] [FiniteDimensional k V]
    (act : D.CongruenceAction q π ρ) (irr : D.Irreducible)
    (lc : IsLocallyConstant σ) (rat : ∀ g, σ (inclusion Γ g) = ρ g)
    (z : Hat J) (h : completedInclusion J.subtype z ∈ q.ker) (v : V) :
    σ (completedInclusion J.subtype z) v =
      (P.chi F i (completedInclusion b z)).val • v := by
  obtain ⟨a,ha⟩ := act.scalar σ irr lc rat _ h
  have eq := (smul_left_inj (H.nonzero P)).mp
    ((ha _).symm.trans (H.completed P F σ lc rat z))
  rw [ha,eq]

theorem on_kernel [IsAlgClosed k] [FiniteDimensional k V]
    (B : IsogenyLevel q J b) (act : D.CongruenceAction q π ρ) (irr : D.Irreducible)
    (lc : IsLocallyConstant σ) (rat : ∀ g, σ (inclusion Γ g) = ρ g)
    (x : q.ker) :
    ∃ y : q.ker, ∀ v, σ x.val v = (P.chi F i y.val).val • v := by
  obtain ⟨z,hz⟩ := B.lift (x := x.val) (by rw [MonoidHom.mem_ker.mp x.property]; exact B.U.one_mem)
  have hz' : completedInclusion J.subtype z ∈ q.ker := hz ▸ x.property
  refine ⟨⟨_,B.kernel z hz'⟩,?_⟩
  intro v
  rw [← hz]
  exact H.scalar_compare P F act irr lc rat z hz' v

theorem trivial_auxiliary [IsAlgClosed k] [FiniteDimensional k V]
    (B : IsogenyLevel q J b) (act : D.CongruenceAction q π ρ) (irr : D.Irreducible)
    (lc : IsLocallyConstant σ) (rat : ∀ g, σ (inclusion Γ g) = ρ g)
    (triv : ∀ x : q.ker, P.chi F i x.val = 1) :
    q.ker ≤ σ.ker := by
  intro x hx
  obtain ⟨y,hy⟩ := H.on_kernel P F B act irr lc rat ⟨x,hx⟩
  apply MonoidHom.mem_ker.mpr
  apply LinearEquiv.ext
  intro v
  simpa [triv y] using hy v

end IsogenyTrace
end
end ACSP.Arithmetic.Dihedral
