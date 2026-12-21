import ACSP.PrimePermutation
import ACSP.ThetaOrbit

/-! # A commutator cannot fix the pullback and induce an odd permutation

The kernel of the isogeny fixes the pullback vector. Translates by a
complementary Lagrangian have distinct weights for this kernel.
-/
namespace ACSP.Arithmetic.Dihedral
open Equiv Perm Module
noncomputable section
variable {p : ℕ} [Fact p.Prime] {k V : Type} [Field k] [AddCommGroup V] [Module k V]

open Theta
variable {M : Type} [AddCommGroup M] {J : Type} [Fintype J]

structure Translates (p : ℕ) [Fact p.Prime] (k V M J : Type) [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup M] [Fintype J] where
  W : M → V ≃ₗ[k] V
  a : M → M → kˣ
  law : Law a W
  L : Set M
  ω : V
  nz : ω ≠ 0
  fixed : Fixed L W ω
  rep : J × ZMod p → M
  distinct : Function.Injective (fun i => weight a L (rep i))
  dim : finrank k V = Fintype.card (J × ZMod p)
  odd : Odd (Fintype.card J)

namespace Translates
variable [Nonempty J] (q : Translates p k V M J)

def basis : Basis (J × ZMod p) k V :=
  basisOfLinearIndependentOfCardEqFinrank (independent q.law q.fixed q.nz q.rep q.distinct)
    q.dim.symm

theorem basis_apply (i : J × ZMod p) : q.basis i = q.W (q.rep i) q.ω := by
  rw [basis,coe_basisOfLinearIndependentOfCardEqFinrank]

theorem det_neg (odd : Odd p) {a : (ZMod p)ˣ} (gen : ∀ x, x ∈ Subgroup.zpowers a)
    (f : V ≃ₗ[k] V) (fix : f q.ω = q.ω)
    (act : ∀ i v, f (q.W (q.rep i) v) = q.W (q.rep (oneCoordinate a J i)) (f v)) :
    (LinearEquiv.det f).val = -1 := by
  classical
  apply permuted_det q.basis f _ _ (sign_coordinate odd gen J q.odd)
  intro i
  rw [q.basis_apply,q.basis_apply,act,fix]

theorem moved [NeZero (2 : k)] {Γ : Type} [Group Γ] (ρ : Γ →* V ≃ₗ[k] V)
    (odd : Odd p) {a : (ZMod p)ˣ} (gen : ∀ x, x ∈ Subgroup.zpowers a)
    (g : Γ) (der : g ∈ commutator Γ)
    (act : ∀ i v, ρ g (q.W (q.rep i) v) =
      q.W (q.rep (oneCoordinate a J i)) (ρ g v)) :
    ρ g q.ω ≠ q.ω := by
  intro fix
  have d : LinearEquiv.det (ρ g) = 1 :=
    Abelianization.commutator_subset_ker (LinearEquiv.det.comp ρ) der
  have e := q.det_neg odd gen (ρ g) fix act
  rw [d,Units.val_one] at e
  exact NeZero.ne (2 : k) (by rw [one_add_one_eq_two.symm,← eq_neg_iff_add_eq_zero]; exact e)

end Translates
end
end ACSP.Arithmetic.Dihedral
