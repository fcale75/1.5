import ACSP.DihedralThetaWeights
import ACSP.ThetaDeterminant

/-! # The pullback vector and the basis indexed by a complement -/
namespace ACSP.Arithmetic.Dihedral
open Inversion
noncomputable section
variable {k V Γ : Type} [Field k] [AddCommGroup V] [Module k V] [Group Γ]
variable {p : ℕ} {T M : Type} [Group T] [AddCommGroup M]
namespace OddTheta
variable (D : OddTheta p k V T M)

/-- The canonical action of the kernel of the isogeny on its pullback. -/
structure Deck (D : OddTheta p k V T M) (L : AddSubgroup M) (ω : V) where
  lift : Multiplicative L →* T
  over : ∀ x, D.E.q (lift x) = .ofAdd x.toAdd.val
  symmetric : ∀ x, D.S.s (lift x) = lift x⁻¹
  fixed : ∀ x, D.θ (lift x) ω = ω

variable [IsAlgClosed k] {D} {L : AddSubgroup M} {ω : V} (d : D.Deck L ω)

theorem Deck.agree (x : Multiplicative L) : d.lift x = D.lift x.toAdd.val := by
  have kill : x^p = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow]
    exact Subtype.ext (by rw [AddSubgroup.coe_nsmul,D.torsion]; rfl)
  exact D.S.odd_eq D.odd D.kill (d.over x) (by rw [d.symmetric,map_inv])
    (by rw [← map_pow,kill,map_one])

include d in
theorem Deck.invariant : Theta.Fixed (L : Set M) D.W ω := by
  intro l hl
  let x := Multiplicative.ofAdd (⟨l,hl⟩ : L)
  have e := d.fixed x
  rw [d.agree] at e
  exact e

variable [Fact p.Prime] {I : Type} [Fintype I]

structure Complement (D : OddTheta p k V T M) (L : AddSubgroup M) (I : Type)
    [Fintype I] where
  rep : I × ZMod p → M
  inj : Function.Injective rep
  iso : D.Isotropic (Set.range rep)
  sum : ∀ x : M, ∃ l ∈ L, ∃ r ∈ Set.range rep, x = l+r
  dim : Module.finrank k V = Fintype.card (I × ZMod p)
  odd : Odd (Fintype.card I)

def Deck.translates (c : D.Complement L I) (nd : D.PerfectPairing) (nz : ω ≠ 0) :
    Translates p k V M I where
  W := D.W
  a := D.factor
  law := D.law
  L := L
  ω := ω
  nz := nz
  fixed := d.invariant
  rep := c.rep
  distinct := fun x y h => c.inj (D.separate nd c.iso c.sum ⟨x,rfl⟩ ⟨y,rfl⟩ h)
  dim := c.dim
  odd := c.odd

end OddTheta
end
end ACSP.Arithmetic.Dihedral
