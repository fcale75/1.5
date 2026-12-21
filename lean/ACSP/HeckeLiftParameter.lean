import ACSP.HeckeCenterIdeal

/-! # Lifting a spectral maximal ideal on a fixed vector to the Hecke centre

Extend the annihilator of the vector to a maximal ideal. Its contraction
contains the spectral ideal because the latter already kills the vector.
No assertion of integrality of the map of centres is required. -/
namespace ACSP.Picard.Sim.Ball
open CosetInduction Weil Generation LocalInertia
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    (q : ℕ)
local notation "G" => GroupAt ℚ_[t] I
local notation "Kq" => fullLevel t I q
local notation "H" => hecke (Kq) k
local notation "R" => Subring.center (H)
local notation "δ" => origin t I k q
variable {V : Type} [AddCommGroup V] [Module k V]
    {σ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V} {y : V}
    (fix : ∀ g ∈ fullLevel t I q, σ g y = y)

theorem lift_character {Z : Type} [CommRing Z] (C : SmoothCenter (G) k Z)
    (sm : Smooth σ) (ny : y ≠ 0) (χ : Z →+* k)
    (max : (RingHom.ker χ).IsMaximal)
    (act : ∀ z, C.act σ sm z y = χ z • y) :
    ∃ n : Ideal (R), n.IsMaximal ∧
      n.comap (heckeCenterMap q C) = RingHom.ker χ ∧ vectorIdeal q σ fix ≤ n := by
  obtain ⟨n,hn,le⟩ := Ideal.exists_le_maximal _ (vectorIdeal_proper q σ fix ny)
  refine ⟨n,hn,?_,le⟩
  have proper : n.comap (heckeCenterMap q C) ≠ ⊤ := by
    intro e
    have h : heckeCenterMap q C 1 ∈ n := Ideal.mem_comap.mp (by rw [e]; trivial)
    rw [map_one] at h
    exact hn.ne_top (top_unique fun x _ => by simpa using n.mul_mem_left x h)
  symm
  apply max.eq_of_le proper
  intro z hz
  apply le
  rw [mem_centerMap q σ fix C sm,act,RingHom.mem_ker.mp hz,zero_smul]

attribute [local instance] WildTraceCenter.ringZ
variable [Nonempty I] [IsAlgClosed k]

set_option maxHeartbeats 1800000 in
theorem lift_parameter (F : Type) [Field F] [Finite F] [Algebra F k] [Algebra.IsAlgebraic F k]
    (P : WildTraceCenter t I k) (tk : (t:k) ≠ 0)
    (sm : Smooth σ) (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)
    (A : Induced σ (upper ℚ_[t] I) diag (K t I) y) (m : ℕ)
    (dist : DistinctOnUnits A.χ (direction (t := t) ℚ_[t] m)) :
    ∃ r : weil t →* Torus k I, WeilRegular r ∧
      ∀ j, ∀ f : ∀ g ∈ fullLevel t I j, σ g y = y,
      ∃ n : Ideal (Subring.center (hecke (fullLevel t I j) k)), n.IsMaximal ∧
        n.comap (heckeCenterMap j P.center) = RingHom.ker (P.eval (diag.comp r)) ∧
        vectorIdeal j σ f ≤ n := by
  obtain ⟨r,reg,support⟩ := P.support tk sm irr A m dist
  obtain ⟨χ,act⟩ := A.central_character (data t I m).compact (data t I m).iw sm irr P.center
  obtain ⟨g,_,ne⟩ := A.witness
  have ny : y ≠ 0 := fun e => ne (congrFun ((congrArg A.f e).trans (map_zero _)) g)
  have max := evaluation_maximal F χ
  have same : RingHom.ker χ = RingHom.ker (P.eval (diag.comp r)) := by
    apply max.eq_of_le (evaluation_maximal F _).ne_top
    intro z hz
    rw [RingHom.mem_ker]
    by_contra live
    obtain ⟨c,nc,scalar⟩ := support z live
    have h := act z y
    rw [scalar,RingHom.mem_ker.mp hz,zero_smul] at h
    exact smul_ne_zero nc ny h
  refine ⟨r,reg,fun j f => ?_⟩
  rw [← same]
  exact lift_character j f P.center sm ny χ max (fun z => act z y)

end
end ACSP.Picard.Sim.Ball
