import ACSP.DepthSimilitude

/-! # Recovering every level from the first two -/
namespace ACSP.Sp.Parameter.Depth
noncomputable section

theorem increment {Q : ℕ} (odd : Odd Q) (n : ℕ) :
    (Q^(n+2)-1)/2 = (Q^n-1)/2 + Q^n*((Q^2-1)/2) := by
  obtain ⟨u,hu⟩ := (odd.pow : Odd (Q^n))
  obtain ⟨v,hv⟩ := (odd.pow : Odd (Q^2))
  rw [pow_add,hu,hv,show (2*v+1-1)/2 = v by omega,
    show (2*u+1-1)/2 = u by omega,
    show (2*u+1)*(2*v+1) = 2*(u+(2*u+1)*v)+1 by ring]
  omega

theorem recurrence {Q a b : ℕ} (odd : Odd Q) (h : ℕ → ℕ)
    (eq : ∀ j : ℕ, 0 < j → h j = a + ((Q^j-1)/2 + (Q^(j-1)-1)/2)*b) :
    ∀ j : ℕ, 0 < j → h (j+1) = h j + Q^(j-1)*(h 2 - h 1) := by
  have step (n : ℕ) : h (n+2) = h (n+1) + Q^n*((Q^2-1)/2*b) := by
    rw [eq (n+2) (by omega),eq (n+1) (by omega),increment odd n,
      Nat.add_sub_cancel,show n+2-1 = n+1 by omega]
    ring
  have base : h 2 - h 1 = (Q^2-1)/2*b := by
    rw [step 0,pow_zero,one_mul,Nat.add_sub_cancel_left]
  rintro (_ | n) pos
  · omega
  rw [base,Nat.add_sub_cancel]
  exact step n

end
end ACSP.Sp.Parameter.Depth

namespace ACSP.Sp.Parameter.Depth
open NumberField IsDedekindDomain HeightOneSpectrum IsLocalRing
open Filter Topology Module
noncomputable section
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "R" => v.adicCompletionIntegers F
variable {I : Type} [Fintype I] [DecidableEq I] {k : Type} [Field k] [CharP k 2]
    {ψ : v.adicCompletion F → kˣ} (A : Base (v.adicCompletionIntegers F).toSubring ψ)
    (i : I) {c π : (v.adicCompletion F)ˣ}
    (p : Valued.v π.val = WithZero.exp (-1 : ℤ))
open Weil
variable {V : Type} [AddCommGroup V] [Module k V]
    (ρ : GroupSp I (v.adicCompletion F) →* V ≃ₗ[k] V)
    (U : Submodule k V)
local notation "Q₀" => Ideal.absNorm v.asIdeal ^ Fintype.card I
variable (fin : ∀ j : ℕ, 0 < j →
      FiniteDimensional k (fixedSpace (v.adicCompletionIntegers F).toSubring (π.val^j) ρ))
    (vis : Visible v A i ρ)
variable {s : (v.adicCompletion F)ˣ} {t : ℤ} (val : Valued.v s.val = WithZero.exp (-t))
    (odd : t % 2 = 1)
variable (E : V ≃ₗ[k] V)
    (tw : ∀ g x, E (ρ g x) = ρ (change s g) (E x))
    (sm : ∀ x, IsLocallyConstant (fun g => ρ g x))


include A in
omit [CharP k 2] [DecidableEq I] in
theorem residue_odd : Odd (Q₀) := by
  have := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have := Finite.of_equiv _ (LocalHamilton.residueEquiv v).toEquiv
  let _ := Fintype.ofFinite (ResidueField (R))
  obtain ⟨r,cp,n,pr,card⟩ := FiniteField.card' (ResidueField (R))
  have ne : r ≠ 2 := by
    rw [← ringChar.eq (ResidueField (R)) r]
    exact Gauss.Reduction.odd (O := (R).toSubring) (residue (R)) A
  rw [← LocalHamilton.residue_card v,Nat.card_eq_fintype_card,card]
  exact (pr.odd_of_ne_two ne).pow.pow

include p fin vis val odd tw sm in
theorem tower_recursion :
    let h := fun j : ℕ => finrank k (fixedSpace (R).toSubring (π.val^j) ρ)
    ∀ j : ℕ, 0 < j → h (j+1) = h j + (Q₀)^(j-1)*(h 2 - h 1) := by
  obtain ⟨a,b,eq⟩ := equal_tower v A i p ρ fin vis val odd E tw sm
  exact recurrence (residue_odd v (I := I) A) _ eq

end
end ACSP.Sp.Parameter.Depth
