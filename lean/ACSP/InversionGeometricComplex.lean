import ACSP.InversionPositiveDegree
import ACSP.InversionWitness

/-!
# From geometric cochains to the inversion argument

The index hypothesis gives vanishing outside degree one. The remaining
conditions here concern the differential, evaluation and the action
on sections. Boundedness follows from the size of the cover. The trace
condition follows from the action on regular functions.
-/
namespace ACSP.Inversion.ProjectivePair
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    {D : Atlas X s o} {inv : s ≫ s = 𝟙 X}

structure Cochains (k : Type) [Field k] (D : Atlas X s o) (inv : s ≫ s = 𝟙 X) where
  C : ℕ → Type
  [group : ∀ n, AddCommGroup (C n)]
  [module : ∀ n, Module k (C n)]
  d : ∀ n, C n →ₗ[k] C (n+1)
  s : ∀ n, C n →ₗ[k] C n
  twice : ∀ n, Function.Involutive (s n)
  sq : ∀ n x, d (n+1) (d n x) = 0
  comm : ∀ n x, d n (s n x) = s (n+1) (d n x)
  vanish : ∀ n, ∀ x : C (n+2), d (n+2) x = 0 → ∃ y, d (n+1) y = x
  [act : ∀ n, Module (D.functions n) (C (n+1))]
  semi : ∀ n a x, s (n+1) (a • x) = onFunctions D inv n a • s (n+1) x
  ev : C 0 →ₗ[k] k
  invariant : ∀ x, ev (s 0 x) = ev x
  noSections : Function.Injective (d 0)
attribute [instance] Cochains.group Cochains.module Cochains.act

variable (L : Cochains k D inv)

theorem bounded (n : ℕ) (hn : D.I.card ≤ n) (x : L.C (n+1)) : x = 0 := by
  have empty (J : D.faces n) : False := by
    have le := Finset.card_le_card J.property.1
    rw [J.property.2] at le
    omega
  have zero : (1 : D.functions n) = 0 := funext fun J => (empty J).elim
  exact (one_smul (D.functions n) x).symm.trans (by rw [zero,zero_smul])

variable [CharP k 2] [IsAlgClosed k] [LocallyOfFiniteType p]

def Cochains.cover (L : Cochains k D inv) (only : OnlyOrigin p s o) : Cover k where
  C := L.C
  d := L.d
  s := L.s
  inv := L.twice
  sq := L.sq
  comm := L.comm
  bounded := ⟨D.I.card,fun n hn x => bounded L n hn (L.d n x)⟩
  vanish := L.vanish
  affine n := affine_degree D inv only n (L.s (n+1)) (L.semi n)
  ev := L.ev
  invariant := L.invariant
  noSections := L.noSections

theorem cocycle (only : OnlyOrigin p s o) (a : L.C 0) (fixed : L.s 0 a = a) :
    ∃ w : L.C 1, L.d 1 w = 0 ∧ L.s 1 w - w = L.d 0 a :=
  (L.cover only).lift_section a fixed

end
end ACSP.Inversion.ProjectivePair
