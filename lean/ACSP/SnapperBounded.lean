import ACSP.SnapperConnecting
import Mathlib.RingTheory.Finiteness.Finsupp
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Inversion.ProjectivePair.Cech Module
noncomputable section
set_option maxHeartbeats 2400000
attribute [local instance] hasExtForEuler
variable {k : Type} [Field k] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k))
    {S : ShortComplex X.Modules} (e : S.ShortExact)


theorem finite_of_exact {A B C : Type 1} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module k A] [Module k B] [Module k C] [Module.Finite k A] [Module.Finite k C]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (ex : Function.Exact f g) : Module.Finite k B := by
  have : Function.Exact f g.rangeRestrict := LinearMap.exact_iff.mpr (by
    rw [LinearMap.ker_rangeRestrict,LinearMap.exact_iff.mp ex])
  exact Module.Finite.of_exact this (by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩)

def bounded (d : ℕ) (L : X.Modules) : Prop :=
  (∀ n, FiniteDimensional k (sheafGroup p L n)) ∧
  ∀ n, d < n → Subsingleton (sheafGroup p L n)

variable {p} {d : ℕ}

include e in
theorem bounded.quotient (a : bounded p d S.X₁) (b : bounded p d S.X₂) :
    bounded p d S.X₃ := by
  constructor
  · intro n
    have := b.1 n
    have := a.1 (n+1)
    exact finite_of_exact _ _ (exact_right p e n)
  intro n hn
  have sub := a.2 (n+1) (by omega)
  have mid := b.2 n hn
  have zero (x : sheafGroup p S.X₃ n) : x = 0 := by
    obtain ⟨u,rfl⟩ := (exact_right p e n x).mp (sub.elim _ _)
    rw [mid.elim u 0,map_zero]
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

include e in
theorem bounded.middle (a : bounded p d S.X₁) (c : bounded p d S.X₃) :
    bounded p d S.X₂ := by
  constructor
  · intro n
    have := a.1 n
    have := c.1 n
    exact finite_of_exact _ _ (exact_middle p e n)
  intro n hn
  have zero (x : sheafGroup p S.X₂ n) : x = 0 := by
    obtain ⟨u,rfl⟩ := (exact_middle p e n x).mp ((c.2 n hn).elim _ _)
    rw [(a.2 n hn).elim u 0,map_zero]
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

end
end ACSP.Polarization.Snapper
