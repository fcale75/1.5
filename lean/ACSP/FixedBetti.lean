import ACSP.FiniteSurfaceLocalization

/-! # The finite-level vanishing theorem suffices for the fixed ternary form -/
namespace ACSP.Picard
open NumberField Auxiliary Matrix Hermitian.QuaternionModel QuasiSplit NegativeLines
open scoped Matrix
noncomputable section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (σ : F →+* ℝ)
local notation "E" => QuadraticAlgebra F a 0
local notation "ι" => algebraMap F (QuadraticAlgebra F a 0)
local instance : NumberField E := NumberField.of_module_finite F E

open Sim.PEL

def FixedBetti (c : Fˣ) : Prop :=
  let d : Fin 3 → Fˣ := ![c,1,1]
  (∀ ν : F →+* ℝ, ν a < 0) → IsCMField E →
    σ (d 0).val < 0 → (∀ i, i ≠ 0 → 0 < σ (d i).val) →
    (∀ ν : F →+* ℝ, ν ≠ σ → ∀ i, 0 < ν (d i).val) →
    Polarized (diagonalForm a d) →
    Sim.Geometric.PELFunctor a d →
    Sim.Geometric.ReducedSimple a d →
    Sim.Geometric.SimpleOver a d (AlgebraicClosure ℚ) →
    1 < Module.finrank ℂ (Variations d (Module.finBasis ℚ F)) →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ b : ℕ,
    ∀ (t : ℕ) [Fact t.Prime], b < t → 3 < t → ℓ ≠ t → ∀ st : SplitAt E t,
    ∀ (τ : (F →ₐ[ℚ] ℚ_[t]) → E →+* ℚ_[t]),
    (∀ i (x : F), τ i (algebraMap F E x) = i x) →
    Sim.Covers τ → Sim.Geometric.SplitFunctor d τ →
    Sim.Geometric.HasSelfDualBasis a d t →
    Sim.Geometric.GlobalIntegralModel d st →
    ∃ (P : Sim.SpectralData t (F →ₐ[ℚ] ℚ_[t]) (AlgebraicClosure (ZMod ℓ)))
      (Y : Sim.Domain (Sim.GU (diagonalForm a d))), Realizes d Y ∧
      Sim.Away.Quadratic.finiteLocalized t (diagonalForm a d) P τ Y

variable {a σ} {c : Fˣ}


open Sim Shear

theorem transfer_bounds {L : Type} [Field L] [StarRing L] [Algebra ℚ L]
    {H : Mat L} {Y Y' : Domain (GU H)} (f : Y.D ≃ₜ Y'.D)
    (act : ∀ (g : GU H) x, f (g • x) = g • f x)
    (bounds : MatrixBounds H Y'.D) : MatrixBounds H Y.D := by
  intro K R hk hr
  obtain ⟨m,b⟩ := bounds _ _ (hk.image f.continuous) (hr.image f.continuous)
  refine ⟨m,?_⟩
  rintro g one ⟨x,hx,hy⟩
  exact b g one ⟨f x,⟨x,hx,rfl⟩,g • x,hy,act g x⟩

set_option maxHeartbeats 3000000 in
theorem FixedBetti.localization (h : FixedBetti a σ c) : FixedLocalization a σ c := by
  let d : Fin 3 → Fˣ := ![c,1,1]
  intro ha cm neg pos other pol pel reduced simple dim ℓ hl
  obtain ⟨b,hb⟩ := h ha cm neg pos other pol pel reduced simple dim ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st τ ex cov split self integral
  obtain ⟨P,Y,hy,v⟩ := hb t gt large ne st τ ex cov split self integral
  refine ⟨P,Y,hy,?_⟩
  have hf := st.subfield (IsScalarTower.toAlgHom ℚ F E)
  have : Nonempty (F →ₐ[ℚ] ℚ_[t]) := Fintype.card_pos_iff.mp
    (by rw [hf.count]; exact Module.finrank_pos)
  obtain ⟨φ,u,hp⟩ := positive_extension ha σ
  obtain ⟨R,hr⟩ := complex_basis (fun i => σ (d i).val) neg pos
  have eq : Sim.pullForm R (witt (1:ℂ)) = φ.mapMatrix (diagonalForm a d) :=
    hr.trans (form_at u d).symm
  obtain ⟨f,hf⟩ := Realizes.equivariant d hy (realizes_polarized ha d σ other φ u hp eq)
  let e := f.trans (toBall φ (conjugate_quadratic ha φ) eq)
  have act (g : GU (diagonalForm a d)) (x : Y.D) : e (g • x) = g • e x := by
    rw [show e (g • x) = toBall φ (conjugate_quadratic ha φ) eq (f (g • x)) from rfl,
      hf,toBall_act]
    rfl
  have ctr : ContractibleSpace Y.D := e.contractibleSpace_iff.mpr Ball.negative_contractible
  have bounds := transfer_bounds (Y := Y) (Y' := domainAt φ (conjugate_quadratic ha φ) eq)
    e act (all_bounds ha u eq other)
  exact (Sim.Away.Quadratic.finite_localized_iff t
    (A := GeneralLinearGroup.map (algebraMap F E) (gramMatrix d)) Y ctr bounds cov
    (CharP.cast_ne_zero_of_ne_of_prime (AlgebraicClosure (ZMod ℓ)) (Fact.out : t.Prime) ne)
    P).mp v

end
end ACSP.Picard
