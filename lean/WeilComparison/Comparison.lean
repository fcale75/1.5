import Covariance
import OAI.RepresentationTheory.Weil.Local.NonarchimedeanTestSpace

/-! # The oscillator group on the same space of complex test functions -/
namespace ACSP.Sp.Parameter.ClassicalModel
open Matrix Weil
open OAI.RepresentationTheory.Weil.Local.FunctionsMetaplectic.Construction
open OAI.RepresentationTheory.Weil.Local.NonarchimedeanTestSpace.Construction
noncomputable section
set_option maxHeartbeats 1400000

variable (P : Type) [NontriviallyNormedField P] [TotallyDisconnectedSpace P] (n : ℕ)

def bruhat : Test ℂ (Fin n) P ≃ₗ[ℂ] schwartzBruhat P n where
  toFun f := ⟨f.val, schwartzBruhat_totallyDisconnected_iff.mpr
    ⟨f.property.1, HasCompactSupport.of_support_subset_isCompact f.property.2 (Set.Subset.refl _)⟩⟩
  invFun f := ⟨f.val, by
    obtain ⟨lc,h⟩ := schwartzBruhat_totallyDisconnected_iff.mp f.property
    exact ⟨lc, h.of_isClosed_subset (lc.isOpen_fiber 0).isClosed_compl (subset_tsupport _)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [LocallyCompactSpace P] [MeasurableSpace P] [BorelSpace P] (ψ : AddChar P ℂ)

def complexAction : Metaplectic P n ψ →* Test ℂ (Fin n) P ≃ₗ[ℂ] Test ℂ (Fin n) P where
  toFun g := ((bruhat P n).trans (weilRepresentation P n ψ g)).trans (bruhat P n).symm
  map_one' := by
    apply LinearEquiv.ext
    intro f
    rw [map_one]
    exact (bruhat P n).symm_apply_apply f
  map_mul' g h := by
    apply LinearEquiv.ext
    intro f
    rw [map_mul]
    rfl

theorem complex_neg (f : Test ℂ (Fin n) P) :
    complexAction P n ψ (metaplecticMinus P n ψ) f = -f := rfl

theorem complex_cov (g : Metaplectic P n ψ) (v : Vec (Fin n) P)
    (f h : Test ℂ (Fin n) P) (a : h.val = operator ψ v f.val) :
    (complexAction P n ψ g h).val =
      operator ψ (act (metaplecticProjection P n ψ g) v) (complexAction P n ψ g f).val :=
  (weilRepresentation_intertwines P n ψ g v (bruhat P n f) (bruhat P n h)).mp a

theorem minus_ne : metaplecticMinus P n ψ ≠ 1 := by
  obtain ⟨f,hf⟩ := Axis.exists_test_one ℂ (Fin n → P)
  intro h
  have e := complex_neg P n ψ f
  rw [h, map_one] at e
  have hz : f.val 0 = -f.val 0 := congrArg (fun u : Test ℂ (Fin n) P => u.val 0) e
  rw [hf] at hz
  norm_num at hz

omit [TotallyDisconnectedSpace P] in
theorem kernel_eq (sgn : ∀ g : Metaplectic P n ψ, metaplecticProjection P n ψ g = 1 →
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ f : schwartzBruhat P n, g.val.val.2 f = ε • f)
    (g : Metaplectic P n ψ) :
    metaplecticProjection P n ψ g = 1 ↔ g = 1 ∨ g = metaplecticMinus P n ψ := by
  constructor
  · intro h
    obtain ⟨a,ha,act⟩ := sgn g h
    rcases sq_eq_one_iff.mp ha with rfl|rfl
    · left
      refine Subtype.ext (Subtype.ext (Prod.ext h (LinearEquiv.ext fun f => ?_)))
      exact (act f).trans (one_smul _ _)
    · right
      refine Subtype.ext (Subtype.ext (Prod.ext h (LinearEquiv.ext fun f => ?_)))
      exact (act f).trans (neg_one_smul ℂ f)
  · rintro (rfl|rfl)
    · exact map_one _
    · rfl

end
end ACSP.Sp.Parameter.ClassicalModel
#print axioms ACSP.Sp.Parameter.ClassicalModel.complex_cov
#print axioms ACSP.Sp.Parameter.ClassicalModel.kernel_eq
