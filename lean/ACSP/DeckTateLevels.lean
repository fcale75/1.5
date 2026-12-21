import ACSP.DeckPointTransfer
import ACSP.DualSingleLine

/-! # Character comparisons can be made after raising the odd level -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Hermitian Module Topology NumberField IsDedekindDomain Filter Inversion Sp Sp.Parameter
open HamiltonCurve PrimeTate
open AlgebraicGeometry CategoryTheory MonObj Inversion.ProjectivePair.Cech
open Inversion.ProjectivePair.Cech.OddCohomology
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F I J k X : Type} [Field F] [NumberField F] [Fintype I]
    [Field k] [CharP k 2] [AddCommGroup X] {B : TatePower F I k J}
    (q : TateQuotient B X)
set_option maxHeartbeats 1800000

variable {A : Over (Spec (CommRingCat.of k))} [GrpObj A]
    (u : Multiplicative X ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ A))
    (v : OddPlace F) (z : standardGroup (I := I) v)

def divided (j : OddIndex) := q.component v (j.rep z.val)

theorem divided_killed (j : OddIndex) : j.n • q.divided v z j = 0 := by
  rw [divided,← map_nsmul,j.recover]
  exact (q.component_zero _ _).mpr z.property

theorem divided_step (j m : OddIndex) : m.n • q.divided v z (m*j) = q.divided v z j := by
  rw [divided,divided,← map_nsmul,m.transport]

def stable (L : A.left.Modules) (c : Additive kˣ) : Prop :=
  ∀ᶠ j : OddIndex in atTop, DeckValue.atPoint u j L (q.divided v z j) c.toMul

variable [IsCommMonObj A]
    {L : A.left.Modules} {c : Additive kˣ} {j : OddIndex}

theorem stable_of_level (h : DeckValue.atPoint u j L (q.divided v z j) c.toMul) :
    q.stable u v z L c := by
  filter_upwards [eventually_ge_atTop j] with r hr
  obtain ⟨m,rfl⟩ := hr
  exact h.raise m (q.divided_step v z j m) (q.divided_killed v z _)

variable [IsProper A.hom] [AlgebraicGeometry.IsIntegral A.left]

theorem stable.compare (hc : q.stable u v z L c)
    {a : kˣ} (h : DeckValue.atPoint u j L (q.divided v z j) a) : a = c.toMul := by
  have t := q.stable_of_level u v z (c := Additive.ofMul a) h
  obtain ⟨r,hr,hr'⟩ := (t.and hc).exists
  exact hr.unique hr'

variable {P : Type} [AddCommGroup P] {E : P → A.left.Modules}
    {invC : P →+ P} {δ : P → (X →+ P)}
    (reps : PicardRepresentatives u E invC δ)

omit [IsCommMonObj A] in
include reps in
theorem stable.add {l m : P} {d : Additive kˣ} (h : q.stable u v z (E l) c)
    (g : q.stable u v z (E m) d) : q.stable u v z (E (l+m)) (c+d) := by
  filter_upwards [h,g] with r hr gr
  exact ⟨hr.choose,DeckValue.onLine.add reps hr.choose_spec gr.choose_spec⟩
end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
