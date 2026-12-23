import ACSP.DihedralAuxiliarySign
import ACSP.DihedralIntegralAxis
import ACSP.DihedralIntegralGraph

/-! # The sign from the two integral tori

Use the elliptic y-factor. The common level and the complementary
isotropic subgroup are both constructed here. No lifting assertion
about the full symplectic group is needed.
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
variable {p : ℕ} [Fact p.Prime] {T M : Type} [Group T] [AddCommGroup M] [Finite M]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {q : Hat Γ →* G} {π : G →* Equiv.Perm M} {D : OddTheta p k V T M}
variable [IsAlgClosed k] [NeZero (2 : k)] [FiniteDimensional k V] [Group.FG Γ]
    {I : Type} [Fintype I] [DecidableEq I] {τ : Equiv.Perm I}
    {e : (I → Fin 2 → ZMod p) ≃+ M} {j : I}
    {X : Type} [Monoid X] [TopologicalSpace X] [T2Space X]
open RankOne Kernel
namespace IsogenyTrace
variable (H : IsogenyTrace A i b ρ)

theorem rank_one_sign (large : 3 < p) (β : Matrix (Fin 2) (Fin 2) ℤ_[p])
    (det : β.det = (p : ℤ_[p])) (tr : β 0 0 + β 1 1 = 2)
    (R₀ : IntegralIsogeny q J b X) (Y : Axis π e j)
    (localize : ∀ g h : Group₂ ℤ_[p], β * g.val = h.val * β →
      R₀.mat (Y.embed h) * R₀.β = R₀.β * R₀.mat (Y.embed g))
    (level : ∀ g, g ∈ J ↔ ∀ x ∈ RankOne.kernel β e, π (q (inclusion Γ g)) x ∈ RankOne.kernel β e)
    (act : D.CongruenceAction q π ρ) (pair : ProductPairing D e τ)
    (deck : D.Deck (RankOne.kernel β e) (H.vector P))
    (dim : Module.finrank k V = p ^ Fintype.card I)
    (bound : Nat.card (Ab q.ker) ∣ 2) (κ : q.ker →* ℤˣ) (lc : IsLocallyConstant κ)
    (nontrivial : ∃ x, κ x = -1) (x : q.ker) :
    lin (P.completed F (completedInclusion i x.val)) = ((κ x).val : k) := by
  obtain ⟨d⟩ := two_bases large β det tr
  let U := torsionLevel π act.torsion (RankOne.kernel β e)
  have eq : ∀ g, g ∈ J ↔ q (inclusion Γ g) ∈ U := level
  let B := R₀.comparison U eq
  let c := d.complement e j pair dim
  apply H.metaplectic P F B R₀.onto act pair.perfect deck c _ bound κ lc nontrivial x
  intro a
  obtain ⟨u,rfl⟩ := lift_unit a
  let g := adapted d.source u
  let h := adapted d.target u
  have same : β * g.val = h.val * β := d.intertwine u
  have mem : Y.embed g ∈ B.U := Y.preserves g h same
  let z : B.U.toSubgroup := ⟨Y.embed g,mem⟩
  have other : B.conjugate z = Y.embed h := by
    apply R₀.cancel
    exact (R₀.relation U eq z).trans (localize g h same).symm
  exact ⟨z,Y.derived large d.source u,other.symm ▸ Y.derived large d.target u,Y.permutes d u⟩

end IsogenyTrace
end
end ACSP.Arithmetic.Dihedral
