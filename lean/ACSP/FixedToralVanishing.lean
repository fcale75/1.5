import ACSP.ToralSeparation
import ACSP.FixedSeparation

/-! # The surface input for Theorem B with comparison only at the level of ideals -/
namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Shear Ball
open scoped Matrix NumberField.AdeleRing
noncomputable section
variable {F I k : Type} [Field F] [NumberField F] {a : F}
    [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
attribute [local instance] hausdorff disconnected_space
variable (t : ℕ) [Fact t.Prime] (H : Mat (QuadraticAlgebra F a 0))
local notation "G" => awayGroup t H
local notation "M" => full t H
local notation "δ" => diagonalAway t H


variable [Fintype I] [Field k]

def toralLocalized (P : ToralCenter t I k) (τ : I → E →+* ℚ_[t]) (Y : Domain (GU H)) : Prop :=
  ∃ W : OpenSubgroup (G), ∀ U : OpenSubgroup (G), U ≤ W → IsCompact (U : Set (G)) →
    let _ : MulAction (GU H) ((G) ⧸ U.toSubgroup) := Cosets.left δ U.toSubgroup
    P.vanishes (Copies.cohomology
      ((atSplit τ (fun _ => 1)).comp (GU H).subtype) ((G) ⧸ U.toSubgroup) Y.D k)

theorem toral_of_localized {P : SpectralData t I k} {τ : I → E →+* ℚ_[t]}
    {Y : Domain (GU H)} (h : localized t H P τ Y) : toralLocalized t H P.toral τ Y := by
  obtain ⟨f,hf,W,hW⟩ := h
  rw [(diagonal_iff t H f).mp hf] at hW
  exact ⟨W,hW⟩

theorem separated_of_toral [Nonempty I] [IsAlgClosed k] {τ : I → E →+* ℚ_[t]}
    {Y : Domain (GU H)} (tk : (t:k) ≠ 0) (P : ToralCenter t I k)
    (h : toralLocalized t H P τ Y) : separated t H k τ Y := by
  obtain ⟨W,hW⟩ := h
  refine ⟨W,?_⟩
  intro U le cp
  let _ : MulAction (GU H) ((G) ⧸ U.toSubgroup) := Cosets.left δ U.toSubgroup
  exact P.distinct _ tk (hW U le cp)

end
end ACSP.Picard.Sim.Away.Quadratic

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

def FixedToralVanishing (c : Fˣ) : Prop :=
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
    ∃ (P : Sim.ToralCenter t (F →ₐ[ℚ] ℚ_[t]) (AlgebraicClosure (ZMod ℓ)))
      (Y : Sim.Domain (Sim.GU (diagonalForm a d))), Realizes d Y ∧
      Sim.Away.Quadratic.toralLocalized t (diagonalForm a d) P τ Y

variable {a σ} {c : Fˣ}

theorem FixedLocalization.toral (h : FixedLocalization a σ c) : FixedToralVanishing a σ c := by
  intro ha cm neg pos other pol pel reduced simple dim ℓ hl
  obtain ⟨b,hb⟩ := h ha cm neg pos other pol pel reduced simple dim ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st τ ex cov split self integral
  obtain ⟨P,Y,hy,v⟩ := hb t gt large ne st τ ex cov split self integral
  exact ⟨P.toral,Y,hy,Sim.Away.Quadratic.toral_of_localized t _ v⟩

set_option maxHeartbeats 1900000 in
theorem FixedToralVanishing.separation (van : FixedToralVanishing a σ c)
    (hc : σ c.val < 0) (oc : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν c.val) :
    FixedSeparation a c := by
  intro ha cm
  let d : Fin 3 → Fˣ := ![c,1,1]
  have neg : σ (d 0).val < 0 := hc
  have pos (i : Fin 3) (ne : i ≠ 0) : 0 < σ (d i).val := by
    fin_cases i
    · exact (ne rfl).elim
    · simp [d]
    · simp [d]
  have other (ν : F →+* ℝ) (n : ν ≠ σ) (i : Fin 3) : 0 < ν (d i).val := by
    fin_cases i <;> simp [d,oc ν n]
  have dim := variations_dimension d (Module.finBasis ℚ F) σ neg pos other
  intro ℓ hl
  obtain ⟨b,h⟩ := van ha cm neg pos other (diagonal_polarized ha d σ)
    (Sim.Geometric.pel_functor d) (Sim.Geometric.reduced_simple d a)
    (Sim.Geometric.simple_geometric d a) (by rw [dim]; decide) ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st τ ex
  have hf := st.subfield (IsScalarTower.toAlgHom ℚ F E)
  have : Nonempty (F →ₐ[ℚ] ℚ_[t]) := Fintype.card_pos_iff.mp
    (by rw [hf.count]; exact Module.finrank_pos)
  have cov := EmbeddingPrime.quadratic hf τ ex
  obtain ⟨P,Y,hY,v⟩ := h t gt large ne st τ ex cov (Sim.Geometric.split_functor d st τ ex)
    (Sim.Geometric.selfDual_at_split d st τ ex) (Sim.Geometric.integral_model d st τ ex)
  exact ⟨Y,hY,Sim.Away.Quadratic.separated_of_toral t _
    (CharP.cast_ne_zero_of_ne_of_prime (AlgebraicClosure (ZMod ℓ)) (Fact.out : t.Prime) ne)
    P v⟩

end
end ACSP.Picard

