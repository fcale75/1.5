import ACSP.ConvolutionComparison
import ACSP.FiniteComparisonDescent

/-! # Localization at the same ideal in two cohomology theories

Surjectivity of the comparison at each principal level lets us recover
descent in the second theory. The comparison identifies the two actions
of the convolution centre and the kernels of every spectral character. -/
namespace ACSP.Picard.Sim.Ball.FiniteComparison
open CosetInduction Filter
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {A B : ℕ → Type} [∀ n, AddCommGroup (A n)] [∀ n, Module k (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module k (B n)]
    {S : PullSystem t I k A} {T : PullSystem t I k B}
    (f : FiniteComparison S T) (d : S.Descent) (e : T.Descent)
local notation "H" q => HeckeFunction (fullLevel t I q) k
local notation "D" q => Subring.center (H q)
local notation "u" q => f.map q (full_neat_pro q)

variable (onto : ∀ q, Function.Surjective (f.map q (full_neat_pro q)))

def inverseMap (q : ℕ) : B q ≃ₗ[k] A q :=
  (LinearEquiv.ofBijective (u q) ⟨f.injective q _,onto q⟩).symm

theorem map_inverse (q : ℕ) (y : B q) :
    (u q) (f.inverseMap onto q y) = y :=
  (f.inverseMap onto q).symm_apply_apply y

def inverseComparison : FiniteComparison T S where
  map q _ := (f.inverseMap onto q).toLinearMap
  injective q _ := (f.inverseMap onto q).injective
  natural := by
    intro n q a h hn hq y
    apply f.injective n (full_neat_pro n)
    change (u n) (f.inverseMap onto n (T.pull h y)) =
      (u n) (S.pull h (f.inverseMap onto q y))
    rw [f.map_inverse,f.natural h _ (full_neat_pro q),f.map_inverse]

include f onto in
theorem zero_iff (q : ℕ) (m : Ideal (D q)) [m.IsMaximal] :
    d.convolutionZero q m ↔ e.convolutionZero q m :=
  ⟨(f.inverseComparison onto).reflect_zero e d q m,f.reflect_zero d e q m⟩

include f onto in
theorem vanishing_iff (P : ParabolicCenter t I k) :
    d.convolutionVanishing P ↔ e.convolutionVanishing P :=
  ⟨(f.inverseComparison onto).reflect_vanishing e d P,f.reflect_vanishing d e P⟩

end
end ACSP.Picard.Sim.Ball.FiniteComparison
