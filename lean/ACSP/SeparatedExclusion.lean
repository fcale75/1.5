import ACSP.NoPrincipalCoefficient
import ACSP.StandardLevel

/-! # Excluding the special unitary character by finite relations

Only the three values of the inducing characters on the indicated
principal unit enter here. The auxiliary theorem about the surface
can therefore be stated without any spectral parameters.
-/
namespace ACSP.Picard.Sim.Ball.PullSystem
open Filter Weil Generation
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    (S : PullSystem t I k B)
local notation "G" => GroupAt ℚ_[t] I
local notation "T" => Torus ℚ_[t] I


theorem restrict_distinct {B' : ℕ → Type} [∀ q, AddCommGroup (B' q)] [∀ q, Module k (B' q)]
    {S' : PullSystem t I k B'} (sep : S.separatesDistinct)
    (f : S'.Limit →ₗ[k] S.Limit) (inj : Function.Injective f)
    (eq : ∀ g x, f (S'.rep g x) = S.rep g (f x)) : S'.separatesDistinct := by
  intro m χ lc dist
  exact (coefficient_iff S' χ).mpr (restrict_noCoefficient S.rep
    ((coefficient_iff S χ).mp (sep m χ lc dist)) f inj eq)

variable [IsAlgClosed k] [NeZero (2 : ZMod t)] {q : ℕ}
    {ψ : ℚ_[t] → kˣ} {ψ₀ : ZMod t → kˣ}
local notation "O" => PadicInt.subring t

set_option maxHeartbeats 900000 in
theorem trace_zero_excluded (tk : (t:k) ≠ 0) (sep : S.separatesDistinct)
    (H : Conductor (t:O) PadicInt.toZMod ψ ψ₀)
    (v : S.Limit) (given : (D t I q).TraceZero ψ₀ PadicInt.toZMod S.rep v) :
    v = 0 := by
  let _ : CompactSpace (PadicInt.subring t) := PadicInt.compactSpace t
  let _ : CompactSpace (P t I q) := compact (invertible t q)
  let _ : TotallyDisconnectedSpace (P t I q) := disconnected (invertible t q)
  have ord := orders (I := I) (invertible t q) tk (padic_lim t)
  by_contra nv
  obtain ⟨x,d,nx,reg,top⟩ := (D t I q).from_trace_zero H.red H.plus H.nt ord S.smooth nv given
  obtain ⟨Q⟩ := exists_simple S.rep x nx
  have h : (D t I q).Highest ψ₀ PadicInt.toZMod Q.σ (Q.N.mkQ (generator S.rep x)) d :=
    fun i X => Q.eigen _ _ (top i X)
  obtain ⟨A,_,dist⟩ := (data t I q).regular_series H padic_valuation ord
    (Q.smooth S.smooth) Q.irreducible Q.nz reg h
  exact S.no_quotient x Q A (sep q _ A.lc dist)

set_option maxHeartbeats 900000 in
theorem unitary_excluded (tk : (t:k) ≠ 0) (sep : S.separatesDistinct)
    (H : Conductor (t:O) PadicInt.toZMod ψ ψ₀)
    (v : S.Limit)
    (deep : ∀ i X, S.rep ((D t I q).block i ((t:O)^(q+1) • X)).val v = v)
    (eig : Frequency.Eigen (S.rep.comp (inclusion t I q))
      ((M t I q).character (padic_nz t) H.add H.trivial) v) : v = 0 := by
  exact S.trace_zero_excluded tk sep H v ((D t I q).unitary_character (M t I q) H
    (padic_nz t) (Depth.standard_full _ _ (padic_nz t) _) (included t I q) deep eig)

set_option maxHeartbeats 900000 in
theorem submodule_excluded (tk : (t:k) ≠ 0) (sep : S.separatesDistinct)
    (H : Conductor (t:O) PadicInt.toZMod ψ ψ₀)
    {V : Type} [AddCommGroup V] [Module k V] (ρ : G →* V ≃ₗ[k] V)
    (f : V →ₗ[k] S.Limit) (inj : Function.Injective f)
    (eq : ∀ g x, f (ρ g x) = S.rep g (f x))
    (v : V)
    (deep : ∀ i X, ρ ((D t I q).block i ((t:O)^(q+1) • X)).val v = v)
    (eig : Frequency.Eigen (ρ.comp (inclusion t I q))
      ((M t I q).character (padic_nz t) H.add H.trivial) v) : v = 0 := by
  apply inj
  rw [map_zero]
  apply S.unitary_excluded (q := q) tk sep H
  · intro i X
    rw [← eq,deep]
  intro g
  rw [MonoidHom.comp_apply,← eq,← map_smul]
  exact congrArg f (eig g)

end
end ACSP.Picard.Sim.Ball.PullSystem
