import ACSP.DihedralDeterminantWitness

/-! # Identification with the prescribed sign

This route uses the abelianization bound only for the auxiliary
quaternionic group over the rationals.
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

open Kernel

omit [IsAlgClosed k] [NeZero (2 : k)] in
theorem identify_sign {C : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    (bound : Nat.card (Ab C) ∣ 2) (κ : C →* ℤˣ) (lc : IsLocallyConstant κ)
    (nontrivial : ∃ x, κ x = -1) (f : C →* Aff k) (hf : IsLocallyConstant f)
    (detected : ∃ x, lin (f x) ≠ 1) (x : C) : lin (f x) = ((κ x).val : k) := by
  obtain ⟨a,ha⟩ := nontrivial
  obtain ⟨d,hd⟩ := detected
  let h := SemidirectProduct.rightHom.comp f
  have hl : IsLocallyConstant h := hf.comp (fun t : Aff k => t.right)
  have ne : Kernel.q C d ≠ Kernel.q C 1 := by
    intro bad
    apply hd
    exact congrArg Units.val ((same_character h hl bad).trans (map_one h))
  have na : Kernel.q C a ≠ Kernel.q C 1 := by
    intro bad
    have e := same_character κ lc bad
    rw [ha,map_one] at e
    exact (by decide : (-1 : ℤˣ) ≠ 1) e
  have two : Nat.card (Ab C) = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp bound with one | two
    · exact (ne (Additive.ofMul.injective ((Nat.card_eq_one_iff_unique.mp one).1.elim
        (Additive.ofMul (Kernel.q C d)) (Additive.ofMul (Kernel.q C 1))))).elim
    exact two
  have same (y z : C) (ey : Kernel.q C y ≠ Kernel.q C 1)
      (ez : Kernel.q C z ≠ Kernel.q C 1) : Kernel.q C y = Kernel.q C z :=
    Additive.ofMul.injective (((Nat.card_eq_two_iff' (Additive.ofMul (Kernel.q C 1))).mp
      two).unique (fun h => ey (Additive.ofMul.injective h))
        (fun h => ez (Additive.ofMul.injective h)))
  by_cases e : Kernel.q C x = Kernel.q C 1
  · rw [same_character κ lc e,map_one,Units.val_one,Int.cast_one]
    exact congrArg Units.val ((same_character h hl e).trans (map_one h))
  have neg := (sq_eq_one_iff.mp (square_of_bound bound f hf d)).resolve_left hd
  rw [same_character κ lc (same x a e na),ha,Units.val_neg,Units.val_one,
    Int.cast_neg,Int.cast_one,← neg]
  exact congrArg Units.val (same_character h hl (same x d e ne))

namespace IsogenyTrace
variable (H : IsogenyTrace A i b ρ)

theorem metaplectic (B : IsogenyLevel q J b) (onto : Function.Surjective q)
    (act : D.CongruenceAction q π ρ) (nd : D.PerfectPairing)
    (deck : D.Deck U (H.vector P)) (c : D.Complement U I)
    (diag : ∀ a : (ZMod p)ˣ, ∃ x : B.U.toSubgroup,
      x.val ∈ commutator G ∧ B.conjugate x ∈ commutator G ∧
      ∀ j, π x.val (c.rep j) = c.rep (oneCoordinate a I j))
    (bound : Nat.card (Ab q.ker) ∣ 2) (κ : q.ker →* ℤˣ) (lc : IsLocallyConstant κ)
    (nontrivial : ∃ x, κ x = -1) (x : q.ker) :
    lin (P.completed F (completedInclusion i x.val)) = ((κ x).val : k) :=
  identify_sign bound κ lc nontrivial
    ((P.completed F).comp ((completedInclusion i).comp q.ker.subtype))
    ((P.locally_constant F).comp_continuous ((completed_cont i).comp continuous_subtype_val))
    (H.linear_nontrivial P F B onto act nd deck c diag) x

end IsogenyTrace
end
end ACSP.Arithmetic.Dihedral
