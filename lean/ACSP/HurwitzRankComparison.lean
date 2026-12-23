import ACSP.HurwitzRankCoordinate

/-! # The finite comparison from the rank bound and a restriction map

Only equivariance on the integral shears and full Fourier exchange
is used. The kernel of the restriction map may be nonzero, provided
its vectors are fixed by the projective group.
-/
namespace ACSP.Hurwitz.LocalModel
open Sp Sp.Parameter Picard Picard.Sim Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "P" => ℚ_[p]
local notation "O" => PadicInt.subring p
variable {c : ℚ_[p]ˣ} (R : Scale c)
variable {k : Type} [Field k] [CharP k 2] (D : OddDivision.Parameters k p)
local notation "W" => Test k (Fin 3) ℚ_[p]
local notation "X" => Fin 3 → ℚ_[p]
local notation "Z" => Fin 3 → ℤ_[p]
local notation "Y" => Fin 3 → ZMod p
open FiniteModel
variable {G V : Type} [Group G] [AddCommGroup V] [Module k V]
    (C : CentralQuotient (ZMod p) G) (ρ : G →* V ≃ₗ[k] V)
local notation "M" => Matrix (Fin 3) (Fin 3) ℤ_[p]
variable {U : Type} [AddCommGroup U] [Module k U]
    (σ : GroupSp (Fin 3) ℚ_[p] →* U ≃ₗ[k] U)

structure Restriction (r : V →ₗ[k] U) : Prop where
  fixed : ∀ x, r x = 0 → ∀ g, ρ g x = x
  shear : ∀ (B : M) (h : B.IsSymm) v,
    r (ρ (C.π (reducedShear B h)) v) = σ (localShear B h) (r v)
  exchange : ∀ v, r (ρ (C.π (Sp.swap (Fin 3) 1)) v) = σ (Sp.swap (Fin 3) 1) (r v)

theorem restrict_coordinate {r : V →ₗ[k] U} (h : Restriction C ρ σ r)
    {f : U →ₗ[k] Test k (Fin 3) ℚ_[p]}
    (e : ∀ g u, f (σ g u) = D.base.Ω c g (f u)) :
    LocalMap D C ρ c (f.comp r) := by
  apply local_map
  · intro B s v
    rw [LinearMap.comp_apply,h.shear,e]
    rfl
  intro v
  rw [LinearMap.comp_apply,h.exchange,e]
  rfl

theorem rank_comparison [IsAlgClosed k] [PerfectRing k 2] (classes : TwoClasses p)
    (T : Formulas (ZMod p) k) (rank : RankBound D σ)
    {r : V →ₗ[k] U} (h : Restriction C ρ σ r) :
    Coordinates C T (other T) ρ := by
  intro x hx
  have nx : r x ≠ 0 := fun z => hx (h.fixed x z)
  obtain ⟨a,f,e,hf⟩ := detect_local D σ rank nx
  have m := restrict_coordinate D C ρ σ h e
  obtain ⟨S⟩ := scale_exists a
  rcases S.depth with hd|hd
  · exact Or.inl (trivial_coordinate S D C ρ m (x := x) hf hd)
  have z := finite_coordinate S D C ρ m (x := x) hf hd
  exact Or.inr (classify_coordinate T _ C ρ classes z)

end
end ACSP.Hurwitz.LocalModel
