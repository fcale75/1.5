import ACSP.WeilArtinSurjective
import ACSP.SplitTorusParameter

/-! # Recovering the inducing character from all coordinates of its parameter -/
namespace ACSP.Picard.Sim
open LocalInertia CategoryTheory
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]

open scoped Classical
local notation "T" => Torus ℚ_[t] I
local notation "W" => weil t

variable [Fintype I]

theorem torus_decomposition (x : T) :
    multiplierUnit x.1 * ∏ i, ∏ j, diagonalUnit i j (x.2 i j) = x := by
  refine Prod.ext ?_ (funext fun i => funext fun j => ?_)
  · simp [Prod.fst_prod,multiplierUnit,diagonalUnit]
  · simp [Prod.snd_prod,multiplierUnit,diagonalUnit,Finset.prod_apply,
      ite_and,Finset.prod_ite_irrel]

theorem torusParameter_injective :
    Function.Injective (torusParameter (t := t) (k := k) (I := I)) := by
  intro η ξ e
  have en (u : ℚ_[t]ˣ) : η (multiplierUnit u) = ξ (multiplierUnit u) ∧
      ∀ i j, η (diagonalUnit i j u) = ξ (diagonalUnit i j u) := by
    obtain ⟨w,rfl⟩ := artin_surjective u
    have h := DFunLike.congr_fun e w
    exact ⟨congrArg Prod.fst h,fun i j => congrFun (congrFun (congrArg Prod.snd h) i) j⟩
  apply MonoidHom.ext
  intro x
  rw [← torus_decomposition x,map_mul,map_mul,(en _).1]
  simp only [map_prod,fun u i j => (en u).2 i j]

end
end ACSP.Picard.Sim
