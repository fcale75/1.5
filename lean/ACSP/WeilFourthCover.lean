import ACSP.WeilTransportGroup
import ACSP.WeilScalarFourth

/-! A perfect group acting on the test functions, with scalar kernel
of exponent dividing four. -/
namespace ACSP.Sp.Parameter
open Matrix Weil
noncomputable section
variable {k I P : Type} [Field k] [NontriviallyNormedField P] [CharZero P]
    [Fintype I] [DecidableEq I] {ψ : Multiplicative P →* kˣ}
    {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}
    {O : Subring P} {φ : Test k I P}
local notation "V" => Test k I P

theorem Datum.fourth_cover (D : Datum O lc φ) (i : I) (sol : ∃ a b : O, a^2 + b^2 = -1) :
    ∃ (G : Type) (_ : Group G) (p : G →* GroupSp I P) (T : G →* (V ≃ₗ[k] V)),
      Group.IsPerfect G ∧ Function.Surjective p ∧
      (∀ g v t f, T g (S lc v t f) = S lc (act (p g) v) t (T g f)) ∧
      ∀ g, p g = 1 → ∃ z : k, z ^ 4 = 1 ∧ ∀ f, T g f = z • f := by
  obtain ⟨onto,perf⟩ := D.perfect_transports i
  let H := transports lc (I := I)
  let A := transportAction lc (I := I)
  let q := transportBase lc (I := I)
  have cov : ∀ (g : H) v t f, A g (S lc v t f) = S lc (act (q g) v) t (A g f) :=
    fun g => g.property
  exact ⟨commutator H, inferInstance, q.comp (commutator H).subtype,
    A.comp (commutator H).subtype, perf, onto, fun g => cov g.val,
    fun g h => D.scalar_fourth sol q A cov g.property h⟩

end
end ACSP.Sp.Parameter
