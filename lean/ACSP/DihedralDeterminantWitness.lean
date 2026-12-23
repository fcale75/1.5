import ACSP.DihedralCommonCommutators
import ACSP.DihedralDeckTranslates
import ACSP.DihedralKernelComparison

/-! # A witness in the congruence kernel

Lift the diagonal element in the derived group. Its determinant is
one, so it cannot fix the pullback vector. On the other side lift
the conjugate independently in the derived group, where the character
is trivial. Their discrepancy gives an explicit witness. This argument
does not require irreducibility or descent of the auxiliary action.
-/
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
variable {p : ℕ} [Fact p.Prime] {T M : Type} [Group T] [AddCommGroup M]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {q : Hat Γ →* G} {π : G →* Equiv.Perm M} {D : OddTheta p k V T M}
variable [IsAlgClosed k] [NeZero (2 : k)] [FiniteDimensional k V] [Group.FG Γ]
    {I : Type} [Fintype I] [Nonempty I] {U : AddSubgroup M}
namespace IsogenyTrace
variable (H : IsogenyTrace A i b ρ)

theorem witness (B : IsogenyLevel q J b) (onto : Function.Surjective q)
    (act : D.CongruenceAction q π ρ) (nd : D.PerfectPairing)
    (deck : D.Deck U (H.vector P)) (c : D.Complement U I)
    (diag : ∀ a : (ZMod p)ˣ, ∃ x : B.U.toSubgroup,
      x.val ∈ commutator G ∧ B.conjugate x ∈ commutator G ∧
      ∀ j, π x.val (c.rep j) = c.rep (oneCoordinate a I j)) :
    ∃ x : q.ker, P.chi F i x.val ≠ 1 := by
  obtain ⟨a,gen⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  obtain ⟨x,hx,hb,perm⟩ := diag a
  obtain ⟨z,hz,hq,t,ht,hker⟩ := B.lift_pair onto x hx hb
  obtain ⟨σ,lc,rat⟩ := linear_extension F ρ
  have move := (deck.translates c nd (H.nonzero P)).moved σ D.odd gen
    _ hz (by
      intro j v
      change σ _ (D.W (c.rep j) v) = D.W (c.rep (oneCoordinate a I j)) (σ _ v)
      rw [act.completed σ lc rat,hq,perm])
  refine ⟨⟨_,hker⟩,?_⟩
  intro eq
  have kill : P.chi F i t = 1 := Abelianization.commutator_subset_ker _ ht
  change P.chi F i (completedInclusion b z * t⁻¹) = 1 at eq
  rw [map_mul,map_inv,kill,inv_one,mul_one] at eq
  apply move
  change σ (completedInclusion J.subtype z) (H.vector P) = H.vector P
  rw [H.completed P F σ lc rat,eq,Units.val_one,one_smul]

theorem linear_nontrivial (B : IsogenyLevel q J b) (onto : Function.Surjective q)
    (act : D.CongruenceAction q π ρ) (nd : D.PerfectPairing)
    (deck : D.Deck U (H.vector P)) (c : D.Complement U I)
    (diag : ∀ a : (ZMod p)ˣ, ∃ x : B.U.toSubgroup,
      x.val ∈ commutator G ∧ B.conjugate x ∈ commutator G ∧
      ∀ j, π x.val (c.rep j) = c.rep (oneCoordinate a I j)) :
    ∃ x : q.ker, lin (P.completed F (completedInclusion i x.val)) ≠ 1 := by
  obtain ⟨x,hx⟩ := H.witness P F B onto act nd deck c diag
  refine ⟨x,fun e => hx (Units.ext ?_)⟩
  rw [P.chi_value,e,inv_one,Units.val_one]

end IsogenyTrace
end
end ACSP.Arithmetic.Dihedral
