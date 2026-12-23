import ACSP.DihedralScalarNorm

/-! # The pullback by the auxiliary isogeny is the p-th tensor power -/
namespace ACSP.Hermitian.Form.UnitPair.Frame
open Matrix Inversion
noncomputable section
variable {D O C I : Type} [DivisionRing D] [StarRing D] [Ring O] [StarRing O]
    [AddCommGroup C] [Fintype I] [DecidableEq I] {ι : OrderEmbedding O D}
variable {m : ℕ}
local notation "J" => Fin 3 ⊕ Fin m
namespace EllipticRows
variable {B : PicardAction ι (Fin 3 ⊕ Fin m) C} (R : EllipticRows B)
local notation "x₀" => (Sum.inl (0 : Fin 3) : Fin 3 ⊕ Fin m)
local notation "y₀" => (Sum.inl (1 : Fin 3) : Fin 3 ⊕ Fin m)
local notation "z₀" => (Sum.inl (2 : Fin 3) : Fin 3 ⊕ Fin m)

variable [CharZero D]

theorem isogeny (u : O) {p n : ℕ} (pure : star (ι.inc u) = -(ι.inc u))
    (sq : ι.inc u * ι.inc u = -(n : D)) (eq : p = 1 + 4*n) :
    B.pull (Matrix.scalar _ (beta u)) R.bundle = p • R.bundle := by
  have odd : Odd p := ⟨2*n,by omega⟩
  apply R.pull_similitude _ _ odd
  · rw [map_scalar]
    apply scalar_multiplier
    have h : ι.inc (beta u) = beta (ι.inc u) := by rw [beta,beta,map_add,map_add,map_one]
    rw [h]
    exact beta_norm _ pure sq eq
  exact ⟨Matrix.scalar _ u,by rw [beta,map_add,map_add,map_one]⟩

end EllipticRows

open NumberField IsDedekindDomain
variable [Algebra ℚ D] (Q : QuaternionModel ℚ D) {r : ℕ} [Fact r.Prime] [Fact (2 < r)]

theorem choose_isogeny (hd : Q.definite)
    (ram : ∀ v : HeightOneSpectrum (𝓞 ℚ), Q.divisionAt v → (r : 𝓞 ℚ) ∈ v.asIdeal)
    (bound : ℕ) :
    ∃ (p n : ℕ) (u : D), bound < p ∧ 3 < p ∧ r < p ∧ p.Prime ∧
      0 < n ∧ p = 1 + 4*n ∧ ¬ IsSquare (1 - (p : ZMod r)) ∧
      star u = -u ∧ u*u = -(n : D) ∧ star (beta u) * beta u = (p : D) ∧
      ∀ {O C : Type} [Ring O] [StarRing O] [AddCommGroup C]
        (ι : OrderEmbedding O D) (t : O), ι.inc t = u →
        ∀ {m : ℕ} (B : PicardAction ι (Fin 3 ⊕ Fin m) C) (R : EllipticRows B),
          B.pull (Matrix.scalar _ (beta t)) R.bundle = p • R.bundle := by
  obtain ⟨p,n,u,large,gt,hr,hp,pos,eq,ns,pure,sq⟩ :=
    LocalQuaternion.auxiliary_element Q hd ram bound
  refine ⟨p,n,u,large,gt,hr,hp,pos,eq,ns,pure,sq,beta_norm u pure sq eq,?_⟩
  intro O C _ _ _ ι t e m B R
  let : CharZero D := (RingHom.charZero_iff (algebraMap ℚ D).injective).mp inferInstance
  exact R.isogeny t (by rw [e,pure]) (by rw [e,sq]) eq

end
end ACSP.Hermitian.Form.UnitPair.Frame
