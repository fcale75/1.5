import ACSP.AdelicDoubleClass
import ACSP.HilbertReciprocity

/-! # A sign comparison on rational relations gives a metaplectic class -/
namespace ACSP.Kernel
noncomputable section
open Filter Relations CircleExtension
variable {ι R : Type} [Group R] {L : LocalGroups ι}

open Hecke QuadraticForms NumberField IsDedekindDomain

def parity (x : Circle) : C2 := Multiplicative.ofAdd (bit x)

theorem parity_one (x : Circle) : parity x = 1 ↔ x = 0 := bit_zero

theorem parity_sum (a : ι → Circle) (two : ∀ i, a i + a i = 0)
    (s : Finset ι) : parity (∑ i ∈ s, a i) = ∏ i ∈ s, parity (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.prod_empty,parity_one]
  | @insert i s hi ih =>
    have h : (∑ j ∈ s, a j) + ∑ j ∈ s, a j = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ => two j
    have eq : parity (a i + ∑ j ∈ s, a j) = parity (a i) * parity (∑ j ∈ s, a j) :=
      congrArg Multiplicative.ofAdd (bit_add (two i) h)
    rw [Finset.sum_insert hi,Finset.prod_insert hi,eq,ih]

theorem parity_finsum (a : ι → Circle) (two : ∀ i, a i + a i = 0)
    (fin : Function.HasFiniteSupport a) :
    parity (∑ᶠ i, a i) = ∏ᶠ i, parity (a i) := by
  have sub : Function.mulSupport (fun i => parity (a i)) ⊆ (↑fin.toFinset : Set ι) := by
    intro i h
    exact fin.mem_toFinset.mpr (mt (parity_one _).mpr h)
  rw [finprod_eq_prod_of_mulSupport_subset _ sub,finsum_eq_sum a fin,parity_sum a two]

variable {F : Type} [Field F] [NumberField F]
    {M : LocalGroups (HeightOneSpectrum (𝓞 F))}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
variable (D : LocalDouble M) (ρ : R →* M.H)

/-- For each rational relation use the same rational pairs at every
place. At a real place the total sign of these pairs must be positive. -/
def LocalDouble.hilbertRelations : Prop :=
  ∀ w : relations R, ∃ (n : ℕ) (d a : Fin n → Fˣ),
    (∀ v : Pl, parity (D.localWord ρ w.val.val v) = ∏ i, hilbertAt v (d i) (a i)) ∧
    ∀ σ : F →+* ℝ, ∏ i, realHilbert σ (d i) (a i) = 1

theorem LocalDouble.hilbert_double [Group.IsPerfect R] (loc : D.detected)
    (h : D.hilbertRelations ρ) : HasDoubleClass ρ := by
  have : Countable Pl := by
    let A := fun n : ℕ => {v : Pl | v.asIdeal.absNorm ≤ n}
    have fin (n : ℕ) : (A n).Finite :=
      Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le n
    apply Set.countable_univ_iff.mp
    exact (Set.countable_iUnion fun n => (fin n).countable).mono fun v _ =>
      Set.mem_iUnion.mpr ⟨v.asIdeal.absNorm,Nat.le_refl _⟩
  apply D.hasDoubleClass ρ loc
  intro w
  obtain ⟨n,d,a,hv,real⟩ := h w
  rw [← parity_one,parity_finsum _ (D.localWord_two ρ _) (D.word_support ρ _)]
  exact (congrArg finprod (funext hv)).trans (hilbert_cancellation d a real)

end
end ACSP.Kernel
