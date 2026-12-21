import ACSP.StandardWitt
import ACSP.SimilarSurface
import ACSP.RationalFrames
import ACSP.UnitaryVanishing

/-!
# The spectral input for a single quasi-split unitary group

Over the rationals all the ternary forms in the proof are similar
to the standard hyperbolic plane plus a line. This removes the need
for a bound uniform in a varying Hermitian form.
-/
namespace ACSP.Picard
open NumberField Auxiliary Matrix Hermitian Hermitian.QuaternionModel Arithmetic QuasiSplit
open scoped Matrix
noncomputable section
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} [IsTotallyReal F] {σ : F →+* ℝ}

section
variable (a : F) [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E

def OneSurface : Prop :=
  IsCMField E → ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ b : ℕ,
    ∀ (t : ℕ) [Fact t.Prime], b < t → 3 < t → ℓ ≠ t → SplitAt E t →
    ∀ (τ : (F →ₐ[ℚ] ℚ_[t]) → E →+* ℚ_[t]),
    (∀ i (x : F), τ i (algebraMap F E x) = i x) →
      (Sim.Away.full t (witt (1 : E))).spectral (AlgebraicClosure (ZMod ℓ)) τ
end

local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition
local notation "E" => QuadraticAlgebra F B.a 0
variable {d : Fin 3 → Fˣ}

set_option maxHeartbeats 700000 in
omit [IsTotallyReal F] in
theorem standard_similarity {z : B.PlaneFrame d} (W : WittFrame z) :
    ∃ R : GL (Fin 3) E,
      Sim.pullForm («E» := QuadraticAlgebra F B.a 0) R (Sim.frameForm z).val = W.c • witt 1 := by
  have e : (Sim.frameForm z).val = W.G := by
    refine Matrix.ext fun i j => B.quad_injective ?_
    exact (Sim.frameForm_gram z i j).symm.trans (W.gram i j)
  rw [e]
  exact Sim.one_form (A := W.A) W.nc W.real W.eq

variable [Subsingleton (F →+* ℝ)] {M : LocalGroups (IsDedekindDomain.HeightOneSpectrum (𝓞 F))}
    {Y : AmbientPlane B d M} {Q : Y.LocalActions}

set_option maxHeartbeats 950000 in
theorem OneSurface.surfaces {c : F} (h : OneSurface B.a) (hd : B.definite)
    (n : NormForms B.a) (sig : Signature (B.hermitian d) σ (basis D 0) c)
    (std : Q.standard) : Q.Surfaces := by
  intro ℓ hl
  obtain ⟨b,v⟩ := h (quadratic_cm (fun ν => (hd ν).1)) ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st w hw z
  refine ⟨Q.away_inclusion st w hw std z,?_⟩
  intro τ ex
  obtain ⟨i⟩ : Nonempty (F →ₐ[ℚ] ℚ_[t]) :=
    Fintype.card_pos_iff.mp (by rw [st.count]; exact Module.finrank_pos)
  obtain ⟨W⟩ := WittFrame.of_signature z n sig
  obtain ⟨R,hr⟩ := standard_similarity W
  exact Sim.Away.Ambient.similar R W.nc hr (Sim.Away.full t (witt (1 : E))) i
    (v t gt large ne (st.of_extensions τ ex) τ ex)

end
end ACSP.Picard
