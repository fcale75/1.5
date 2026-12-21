import ACSP.ReindexPlaces
import ACSP.PlaneApproximation

/-! # The binary isometry group as the stabilizer of the third vector -/
namespace ACSP.Hermitian.QuaternionModel
open Module
noncomputable section
variable {F A : Type} [Field F] [Ring A] [StarRing A] [Algebra F A]
    (B : QuaternionModel F A) (d : Fin 3 → Fˣ)

def axes : Fin 2 ⊕ Fin 1 ≃ Fin 3 := finSumFinEquiv

abbrev firstTwo (d : Fin 3 → Fˣ) := (d ∘ axes) ∘ Sum.inl

theorem axis_range (g : (B.hermitian d).group) :
    B.reindex d axes g ∈ (B.block (d ∘ axes)).range ↔
      g.val (Pi.basisFun A (Fin 3) 2) = Pi.basisFun A (Fin 3) 2 := by
  let j : Fin 2 ⊕ Fin 1 := .inr 0
  let a := Pi.basisFun A (Fin 2 ⊕ Fin 1) j
  let b := Pi.basisFun A (Fin 3) 2
  have ab : a ∘ axes.symm = b := reindex_basis axes j
  have ax : a ∘ Sum.inl = 0 := by funext i; simp [a,j,Pi.basisFun_apply]
  have step : (B.reindex d axes g).val a = a ↔ g.val b = b := by
    rw [reindex_apply,ab]
    constructor
    · intro h
      funext i
      have eq := congrFun h (axes.symm i)
      rw [Function.comp_apply,Equiv.apply_symm_apply] at eq
      exact eq.trans (congrFun ab i)
    intro h
    rw [h,← ab]
    simp [Function.comp_def]
  change _ ↔ g.val b = b
  rw [← step]
  constructor
  · rintro ⟨k,hk⟩
    rw [← hk]
    funext i
    cases i with
    | inl i =>
      change k.val (a ∘ Sum.inl) i = _
      rw [ax,map_zero]
      exact (congrFun ax i).symm
    | inr _ => rfl
  intro fix
  apply FixesComplement.mem
  intro x hx
  have eq : x = x j • a := by
    funext i
    cases i with
    | inl i =>
      have e : x (.inl i) = 0 := congrFun hx i
      simp [e,a,j,Pi.basisFun_apply]
    | inr i =>
      fin_cases i
      simp [a,j,Pi.basisFun_apply]
  exact (congrArg (B.reindex d axes g).val eq).trans (by rw [map_smul,fix]; exact eq.symm)

end
end ACSP.Hermitian.QuaternionModel
