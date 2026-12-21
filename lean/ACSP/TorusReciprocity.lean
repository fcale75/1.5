import ACSP.SimPadic

/-!
# Wild inertia and the three characters at each split place

Use the map from the Weil group to the multiplicative group of the
local field. Its image on wild inertia contains the principal units.
An unramified normalization, or a common character on a linear factor,
does not affect the ratios of the three restrictions to wild inertia.
-/
namespace ACSP.Picard.Sim
open Topology
open scoped Classical
noncomputable section
variable {I W k : Type} [Group W] [TopologicalSpace W] [Field k]
    {t : ℕ} [Fact t.Prime] {N : Subgroup W}

def diagonalUnit (i : I) (j : Fin 3) : ℚ_[t]ˣ →* Torus ℚ_[t] I where
  toFun u := (1,fun l a => if l = i ∧ a = j then u else 1)
  map_one' := Prod.ext rfl (funext fun l => funext fun a => by simp)
  map_mul' x y := Prod.ext (one_mul _).symm (funext fun l => funext fun a => by
    change (if l = i ∧ a = j then x*y else 1) = (if l = i ∧ a = j then x else 1) *
      (if l = i ∧ a = j then y else 1)
    split <;> simp)

theorem continuous_diagonalUnit (i : I) (j : Fin 3) :
    Continuous (diagonalUnit (t := t) i j) := by
  refine continuous_const.prodMk (continuous_pi fun l => continuous_pi fun a => ?_)
  change Continuous (fun u : ℚ_[t]ˣ => if l = i ∧ a = j then u else 1)
  by_cases h : l = i ∧ a = j <;> simp [h] <;> fun_prop

structure ToralParameter (k I : Type) [Field k] (t : ℕ) [Fact t.Prime] (N : Subgroup W) where
  artin : W →* ℚ_[t]ˣ
  continuous : Continuous artin
  wild : ∀ u : ℚ_[t]ˣ, (∃ y : PadicInt.subring t, u.val = 1 + (t:ℚ_[t])*y.val) →
    ∃ w ∈ N, artin w = u
  twist : (Torus ℚ_[t] I →* kˣ) → I → Fin 3 → W →* kˣ
  smooth : ∀ χ : Torus ℚ_[t] I →* kˣ, IsLocallyConstant χ → ∀ i j, IsLocallyConstant (twist χ i j)
  same : ∀ χ : Torus ℚ_[t] I →* kˣ, IsLocallyConstant χ → ∀ i j, ∀ w ∈ N, twist χ i j w = twist χ i 0 w

namespace ToralParameter
variable (T : ToralParameter k I t N)

def characters (χ : Torus ℚ_[t] I →* kˣ) (i : I) (j : Fin 3) : W →* kˣ :=
  T.twist χ i j * χ.comp ((diagonalUnit i j).comp T.artin)

theorem reciprocity (q : ℕ) :
    Reciprocity (fun _ => N) (direction (t := t) ℚ_[t] q) T.characters := by
  intro χ lc
  constructor
  · intro i j
    have eval := lc.comp_continuous ((continuous_diagonalUnit i j).comp T.continuous)
    exact ((T.smooth χ lc i j).prodMk eval).comp (fun z => z.1*z.2)
  intro i
  have step : ∃ y : PadicInt.subring t,
      (stepUnit ℚ_[t] q (1 : ZMod t)).val = 1 + (t : ℚ_[t])*y.val := by
    refine ⟨(t : PadicInt.subring t)^(2*q),?_⟩
    change 1 + (t:ℚ_[t])^(2*q+1) * (1 : ZMod t).val = _
    rw [ZMod.val_one,Nat.cast_one,mul_one,pow_succ,mul_comm _ (t:ℚ_[t])]
    simp
  obtain ⟨w,hw,h⟩ := T.wild _ step
  refine ⟨w,hw,T.twist χ i 0 w,fun j => ?_⟩
  change T.twist χ i j w * χ (diagonalUnit i j (T.artin w)) = _
  rw [T.same χ lc i j w hw,h]
  rfl

end ToralParameter
end
end ACSP.Picard.Sim
