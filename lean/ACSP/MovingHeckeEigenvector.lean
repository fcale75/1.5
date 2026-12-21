import ACSP.JointZeroEigenvector

/-! # Retaining a nontrivial eigenvalue on the common Hecke kernel -/
namespace ACSP.OddDivision
open Module ClassSet Picard Weil
noncomputable section
variable {k V Q : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (T : Q → End k V)

variable {G : Type} [Group G] (π : G →* V ≃ₗ[k] V)
    (comm : ∀ q r, Commute (T q) (T r))
    (act : ∀ q g z, T q (π g z) = π g (T q z))


def squareKernel : Submodule k V := ⨅ q : Q, ((T q).comp (T q)).ker

omit [FiniteDimensional k V] in
theorem mem_squareKernel (x : V) :
    x ∈ squareKernel T ↔ ∀ q, T q (T q x) = 0 := by
  simp only [squareKernel,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.comp_apply]

variable [IsAlgClosed k]

include comm act in
theorem moved_on_joint_kernel {g : G} {x : V} (sq : ∀ q, T q (T q x) = 0)
    (move : π g x ≠ x) {n : ℕ} (nn : (n:k) ≠ 0) (per : π g ^ n = 1) :
    ∃ y : V, (∀ q, T q y = 0) ∧ ∃ c : k, c ≠ 1 ∧ y ≠ 0 ∧ π g y = c • y := by
  have st : Stable π (squareKernel T) := by
    intro h z hz
    apply (mem_squareKernel T _).mpr
    intro q
    rw [act,act,(mem_squareKernel T z).mp hz q,map_zero]
  let σ := Shear.restrict π (squareKernel T) st
  have ne : σ g ≠ 1 := by
    intro e
    let z : squareKernel T := ⟨x,(mem_squareKernel T x).mpr sq⟩
    have he : σ g z = z := by rw [e]; rfl
    exact move (congrArg Subtype.val he)
  have pow : σ g ^ n = 1 := by
    rw [← map_pow]
    apply LinearEquiv.ext
    intro y
    apply Subtype.ext
    change π (g^n) y.val = y.val
    rw [map_pow,per]
    rfl
  obtain ⟨c,z,nz,ev,bad⟩ := moved_of_invertible_period ne nn pow
  have h : c ≠ 1 := by
    intro eq
    rw [eq,one_smul] at ev
    exact bad ev
  let L := Module.End.eigenspace (π g).toLinearMap c
  have stable (q : Q) (y : V) (hy : y ∈ L) : T q y ∈ L := by
    have e : π g y = c • y := Module.End.mem_eigenspace_iff.mp hy
    apply Module.End.mem_eigenspace_iff.mpr
    change π g (T q y) = c • T q y
    rw [← act,e,map_smul]
  have hz : z.val ∈ L :=
    Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val ev)
  obtain ⟨y,hy,ny,killed⟩ := joint_zero T comm L stable hz
    (fun e => nz (Subtype.ext e)) ((mem_squareKernel T _).mp z.property)
  exact ⟨y,killed,c,h,ny,Module.End.mem_eigenspace_iff.mp hy⟩

end
end ACSP.OddDivision
