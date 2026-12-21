import ACSP.TorusNormalization

/-! # The parameter of a character of the whole torus -/
namespace ACSP.Picard.Sim
open Ball LocalInertia Filter Topology
open scoped Classical
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]
local notation "T" => Torus ℚ_[t] I
local notation "W" => weil t

def multiplierUnit : ℚ_[t]ˣ →* (T) where
  toFun u := (u,1)
  map_one' := rfl
  map_mul' _ _ := Prod.ext rfl (one_mul _).symm

def torusParameter (η : (T) →* kˣ) : (W) →* Torus k I where
  toFun w := (η (multiplierUnit (artin t w)),fun i j => η (diagonalUnit i j (artin t w)))
  map_one' := by
    refine Prod.ext ?_ (funext fun i => funext fun j => ?_) <;> simp
  map_mul' w w' := by
    refine Prod.ext ?_ (funext fun i => funext fun j => ?_) <;> simp

theorem torusParameter_smooth [Finite I] {η : (T) →* kˣ} (lc : IsLocallyConstant η) :
    IsLocallyConstant (torusParameter η) := by
  let _ : TopologicalSpace kˣ := ⊥
  let _ : DiscreteTopology kˣ := ⟨rfl⟩
  apply (IsLocallyConstant.iff_continuous _).mpr
  have h := (IsLocallyConstant.iff_continuous _).mp lc
  exact (h.comp ((continuous_id.prodMk continuous_const).comp artin_continuous)).prodMk
    (continuous_pi fun i => continuous_pi fun j =>
      h.comp ((continuous_diagonalUnit i j).comp artin_continuous))

def constituent (φ : (W) →* Torus k I) (i : I) (j : Fin 3) : (W) →* kˣ where
  toFun w := (φ w).2 i j
  map_one' := by rw [map_one]; rfl
  map_mul' _ _ := by rw [map_mul]; rfl

theorem normalized_parameter [Fintype I] (μ : kˣ) (ν : I → Fin 3 → kˣ) (ξ : (T) →* kˣ) :
    constituent (torusParameter (normalized μ ν ξ)) = (splitParameter ν).characters ξ :=
  funext fun i => funext fun j => MonoidHom.ext (normalized_coordinate μ ν ξ i j)

theorem normalized_multiplier [Fintype I] (μ : kˣ) (ν : I → Fin 3 → kˣ) (ξ : (T) →* kˣ) (w : W) :
    (torusParameter (normalized μ ν ξ) w).1 =
      unramifiedTwist t μ w * ξ (multiplierUnit (artin t w)) := by
  change torusTwist μ ν (multiplierUnit (artin t w)) * _ = _
  simp [torusTwist,multiplierUnit,artin_degree,unramifiedTwist]

end
end ACSP.Picard.Sim
