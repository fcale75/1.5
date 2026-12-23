import ACSP.DiagramExponents

namespace ACSP.Polarization.Finiteness
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
variable {ι : Type} [DecidableEq ι]
namespace Diagram

variable [Fintype ι] [CharP k 2]

/-- A class of diagrams admitting resolutions by sums of negative twists.
The kernel need only belong to the same class. -/
def Resolvable
    (C : ∀ {U : Type} [AddCommGroup U] [Module k U], (Finset ι → Submodule k U) → Prop) :
    Prop :=
  ∀ {U : Type} [AddCommGroup U] [Module k U] (M : Finset ι → Submodule k U), C M →
    ∃ (r : ℕ) (_ : 0 < r) (G : Type) (_ : Finite G)
      (f : ((G × Weight ι r) →₀ k) →ₗ[k] U),
      (∀ J : Finset ι, J.Nonempty → (monomials negative k J).map f = M J) ∧
      C (fiber (monomials negative k) f)

theorem finite_of_resolution
    {C : ∀ {U : Type} [AddCommGroup U] [Module k U], (Finset ι → Submodule k U) → Prop}
    (res : Resolvable C) (M : Finset ι → Submodule k V) (h : C M) (n : ℕ) : small M n := by
  suffices aux : ∀ d n : ℕ, Fintype.card ι ≤ n+d →
      ∀ {U : Type} [AddCommGroup U] [Module k U] (N : Finset ι → Submodule k U), C N → small N n by
    exact aux (Fintype.card ι) n (by omega) M h
  intro d
  induction d with
  | zero =>
    intro n le U ug um N _
    exact above n le
  | succ d ih =>
    intro n le U ug um N c
    obtain ⟨r,hr,G,fg,f,onto,ker⟩ := res N c
    exact shift (mono_monomials _) f onto n (negative_twists hr n) (ih (n+1) (by omega) _ ker)

end Diagram
end
end ACSP.Polarization.Finiteness
