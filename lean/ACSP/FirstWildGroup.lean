import ACSP.ResiduePowers

/-! # The first positive lower ramification group is the image of wild inertia -/
namespace ACSP.LocalInertia
open IsUltrametricDist
attribute [local instance] closureNorm ultra
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
local notation "Ω" => AlgebraicClosure K
local notation "G" => Gal(AlgebraicClosure K/K)
variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [IsGalois K E]
    [ProperSpace K] {u : AlgebraicClosure K} {p : ℕ} [Fact p.Prime]

/- For integral x choose a positive Frobenius power q fixing its residue.
Both x^q and x-x^q then move by strictly less than a uniformizer. -/
set_option maxHeartbeats 900000 in
theorem first_lower (small : ‖(p:K)‖ < 1) (mem : u ∈ E) (pos : 0 < ‖u‖)
    (mx : ∀ x ∈ E, ‖x‖ < 1 → ‖x‖ ≤ ‖u‖) :
    lowerWild E u 0 = (wild K : Set G) := by
  refine Set.Subset.antisymm (fun _ h => h.1) ?_
  intro g hg
  change g ∈ wild K at hg
  refine ⟨hg,?_⟩
  intro x hx le
  by_cases z : x = 0
  · simp [z]
  let _ : NormedAlgebra K Ω := spectralNorm.normedAlgebra K Ω
  have : ProperSpace E := FiniteDimensional.proper K E
  have : IsUltrametricDist E := by
    constructor
    intro a b c
    exact _root_.dist_triangle_max a.val b.val c.val
  have sp : ‖(p:Ω)‖ < 1 := by rw [← map_natCast (algebraMap K Ω),norm_base]; exact small
  have se : ‖(p:E)‖ < 1 := by rw [← map_natCast (algebraMap K E),norm_algebraMap']; exact small
  obtain ⟨q,dv,near⟩ := Hecke.return_power se (x := (⟨x,hx⟩ : E)) le
  have close : ‖x^q-x‖ < 1 := near
  have hxg : g x ∈ E := by
    let y := g.restrictNormal E (⟨x,hx⟩ : E)
    have e : y.val = g x := g.restrictNormal_commutes E (⟨x,hx⟩ : E)
    exact e ▸ y.property
  have inE := E.sub_mem hxg hx
  have sm := (hg x z).trans_le le
  have first : ‖g (x^q) - x^q‖ < ‖u‖ := by
    rw [_root_.map_pow]
    exact Hecke.power_contraction sp (by rwa [norm_act]) le sm dv pos (mx _ inE sm)
  have second : ‖g (x^q-x) - (x^q-x)‖ < ‖u‖ := by
    by_cases hz : x^q-x = 0
    · simpa [hz] using pos
    exact (hg _ hz).trans_le (mx _ (E.sub_mem (pow_mem hx q) hx) close)
  have bound : ‖g x - x‖ < ‖u‖ := by
    rw [show g x - x = (g (x^q) - x^q) + -(g (x^q-x) - (x^q-x)) by rw [map_sub]; ring]
    apply (norm_add_le_max _ _).trans_lt
    rw [norm_neg]
    exact max_lt first second
  have t := mx _ (E.div_mem inE mem) (by rw [norm_div,div_lt_one pos]; exact bound)
  rw [norm_div,div_le_iff₀ pos] at t
  simpa only [zero_add,sq] using t

end
end ACSP.LocalInertia
