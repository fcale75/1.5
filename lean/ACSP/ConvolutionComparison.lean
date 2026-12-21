import ACSP.HeckeDoublePullback
import ACSP.ConvolutionVanishing
import ACSP.NeatFiniteComparison

/-! # Hecke compatibility follows from ordinary pullback compatibility

Compute both actions on a common refinement. The comparison need
only be injective to transport vanishing back to the source. -/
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

theorem intertwine (q : ℕ) (a : H q) (x : A q) :
    (u q) (d.convolutionAction q a x) = e.convolutionAction q a ((u q) x) := by
  obtain ⟨n,⟨h,i,r⟩,⟨_,j,s⟩⟩ :=
    ((d.pull_convolution q a).and (e.pull_convolution q a)).exists
  apply e.inj q
  rw [← T.inc_res h,← T.inc_res h (e.convolutionAction q a ((u q) x))]
  apply congrArg (T.inc n)
  have nat (y : A q) : T.res q n h ((u q) y) = (u n) (S.res q n h y) :=
    (f.natural (Admits.refine h) _ (full_neat_pro q) y).symm
  rw [nat,r,s,map_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [map_smul,f.natural (i z) _ (full_neat_pro q)]

include f in
theorem reflect_zero (q : ℕ) (m : Ideal (D q)) [m.IsMaximal]
    (van : e.convolutionZero q m) : d.convolutionZero q m := by
  let _ : Module (D q) (A q) := Module.compHom (A q)
    ((d.convolutionAction q).comp (Subring.center _).subtype)
  let _ : Module (D q) (B q) := Module.compHom (B q)
    ((e.convolutionAction q).comp (Subring.center _).subtype)
  apply (localization_zero_iff m.primeCompl (A q)).mpr
  intro x
  obtain ⟨v,h⟩ := (localization_zero_iff m.primeCompl (B q)).mp van ((u q) x)
  refine ⟨v,f.injective q (full_neat_pro q) ?_⟩
  change (u q) (d.convolutionAction q v.val.val x) = (u q) 0
  rw [f.intertwine d e,map_zero]
  exact h

include f in
theorem reflect_vanishing (P : ParabolicCenter t I k) (van : e.convolutionVanishing P) :
    d.convolutionVanishing P := by
  intro r reg fin max
  exact (van r reg fin max).mono fun q h m _ eq => f.reflect_zero d e q m (h m eq)

end
end ACSP.Picard.Sim.Ball.FiniteComparison
