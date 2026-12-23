import ACSP.HurwitzShearExchange

/-! # Descent of a local Weil coordinate to the finite level -/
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

structure LocalMap (c : ℚ_[p]ˣ) (b : V →ₗ[k] Test k (Fin 3) ℚ_[p]) : Prop where
  fixed : ∀ v, AtLevel D.base c (b v)
  shear : ∀ (B : M) (h : B.IsSymm) v,
    b (ρ (C.π (reducedShear B h)) v) = D.base.Ω c (localShear B h) (b v)
  exchange : ∀ v, b (ρ (C.π (Sp.swap (Fin 3) 1)) v) = fourier D.base c (b v)

variable {b : V →ₗ[k] Test k (Fin 3) ℚ_[p]} (h : LocalMap D C ρ c b)
    {x : V} (hx : b x ≠ 0)

include h hx

theorem finite_coordinate (hd : R.d = p) :
    Coordinate C (finiteWeil R D C.two) ρ x := by
  refine ⟨(sample R).comp b,?_,detect R D.base (h.fixed x) hx⟩
  apply on_generators (ρ.comp C.π) (finiteWeil R D C.two).Ω ((sample R).comp b)
  · intro B s v
    rw [MonoidHom.comp_apply,LinearMap.comp_apply,h.shear,sample_shear R D hd C.two]
    rfl
  intro v
  rw [MonoidHom.comp_apply,LinearMap.comp_apply,h.exchange,
    sample_fourier R D hd C.two (h.fixed v)]
  rfl

theorem trivial_coordinate (hd : R.d = 1) :
    ∃ l : Module.Dual k V, (∀ g v, l (ρ g v) = l v) ∧ l x ≠ 0 := by
  refine ⟨atOrigin.comp b,?_,origin_detects R D.base hd (h.fixed x) hx⟩
  let τ : GroupSp (Fin 3) (ZMod p) →* k ≃ₗ[k] k := 1
  intro g v
  obtain ⟨a,rfl⟩ := C.onto g
  refine on_generators (ρ.comp C.π) τ (atOrigin.comp b) ?_ ?_ a v
  · intro B s u
    rw [MonoidHom.comp_apply,LinearMap.comp_apply,h.shear]
    exact origin_fixed R D.base hd _ (h.fixed u)
  intro u
  rw [MonoidHom.comp_apply,LinearMap.comp_apply,h.exchange]
  exact origin_fixed R D.base hd _ (h.fixed u)

end
end ACSP.Hurwitz.LocalModel
