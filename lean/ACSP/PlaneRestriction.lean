import ACSP.AffineWitness

/-! # One rational noncongruence character suffices for both hyperplanes -/
namespace ACSP.Arithmetic.Dihedral
open Levels Inversion
noncomputable section
variable {k R M Z : Type} [Field k] [Group R] [AddCommGroup M] [Module k M]
    [AddCommGroup Z] [Module k Z] {D : Evaluation k M Z}
variable {A : Action D R} {s u : A.Δ}
namespace Plane
variable (p : Plane A s u)

open Kernel
variable {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {ρ : Γ →* G} {U : OpenSubgroup G} (cp : IsCompact (U : Set G))
    {S T : Subgroup Γ} (i : lattice ρ U →* A.Δ)

theorem fixes_classes (x : A.Δ) (fix : A.classes x (D.π p.w) = D.π p.w) :
    A.classes x = 1 := by
  apply LinearEquiv.ext
  intro z
  obtain ⟨w,rfl⟩ := D.surj z
  change A.classes x (D.π w) = D.π w
  rw [p.decompose w,map_add,map_smul,map_smul,p.on_axis,smul_zero,add_zero,map_smul,fix]

variable (F : Type) [Field F] [Finite F] [Algebra F k] [Algebra.IsAlgebraic F k]
    [Group.FG A.Δ]

include p F in
theorem restrict_pair (h : PrimeInvariance ρ U)
    (bound : Nat.card (Ab (congruence ρ U cp).ker) ∣ 2)
    (central₀ : ∀ z : lattice ρ U, z.val ∈ S → Commute (i z) s)
    (central₁ : ∀ z : lattice ρ U, z.val ∈ T → Commute (i z) (u*s))
    (g : Γ) (conj : ∀ z ∈ S, g*z*g⁻¹ ∈ T)
    (persist : ∀ V : Set G, IsOpen V → 1 ∈ V →
      ∃ z : lattice ρ U, z.val ∈ S ∧ ρ z.val ∈ V ∧ A.classes (i z) ≠ 1) :
    ∃ κ : (Arithmetic.p ρ U).ker →* ℤˣ, IsLocallyConstant κ ∧
      Nonempty (Pair κ (inside ρ U S) (inside ρ U T) k) := by
  rw [Nat.card_congr (abEquiv (kernelEquiv ρ U cp)).toEquiv] at bound
  have first := witness cp i (S := S) (p.completed F) (p.locally_constant F) (by
    intro V op one
    obtain ⟨z,hz,small,moves⟩ := persist V op one
    refine ⟨z,hz,small,fun bad => moves (p.fixes_classes (i z) ?_)⟩
    have e := p.on_classes F (i z)
    rwa [bad,one_smul] at e)
  have second := conjugate_witness cp i h _ (p.locally_constant F) g conj first
  exact p.pair_of_commuting F (onKernel cp i) (cont_kernel cp i) bound
    (commute_inside cp i s central₀) (commute_inside cp i (u*s) central₁) first second

end Plane
end
end ACSP.Arithmetic.Dihedral
