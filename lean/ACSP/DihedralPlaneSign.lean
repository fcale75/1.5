import ACSP.DihedralSignedAction

/-! # Restrict the action on the affine line with the prescribed sign -/
namespace ACSP.Arithmetic.Dihedral
open Levels Inversion Kernel
noncomputable section
variable {k R M Z : Type} [Field k] [Group R] [AddCommGroup M] [Module k M]
    [AddCommGroup Z] [Module k Z] {D : Evaluation k M Z}
variable {A : Action D R} {s u : A.Δ} (d : Plane A s u)
    (k₀ : Type) [Field k₀] [Finite k₀] [Algebra k₀ k] [Algebra.IsAlgebraic k₀ k]
    [Group.FG A.Δ]
    {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G]
    {ρ : Γ →* G} {U : OpenSubgroup G} (cp : IsCompact (U : Set G))
    {S T : Subgroup Γ} (i : lattice ρ U →* A.Δ)
    {κ : (p ρ U).ker →* ℤˣ}

def Plane.signed_restriction
    (sign : ∀ x, lin (d.completed k₀ (onKernel cp i x)) = ((κ x).val : k))
    (first : ∀ z : lattice ρ U, z.val ∈ S → Commute (i z) s)
    (second : ∀ z : lattice ρ U, z.val ∈ T → Commute (i z) (u*s)) :
    ReflectedAction κ (inside ρ U S) (inside ρ U T) k where
  f := (d.completed k₀).comp (onKernel cp i)
  lc := (d.locally_constant k₀).comp_continuous (cont_kernel cp i)
  sign := sign
  s := d.affine s
  t := d.affine (u*s)
  left := d.first.1
  right := d.second.1
  distinct := by rw [d.first.2,d.second.2]; exact d.ne
  first := by
    intro x h
    have e := (commute_inside cp i s first x h).map (d.completed k₀)
    rwa [d.on_rational] at e
  second := by
    intro x h
    have e := (commute_inside cp i (u*s) second x h).map (d.completed k₀)
    rwa [d.on_rational] at e

end
end ACSP.Arithmetic.Dihedral
