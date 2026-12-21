import ACSP.RationalActionModels
import ACSP.HamiltonIntegralModels
import ACSP.OddIsometryForm

/-! # The standard quaternionic model gives the defining rational action -/
namespace ACSP.Arithmetic.IntegralRows
open Hermitian Hermitian.QuaternionModel Module NumberField Principal
open scoped Classical
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D W : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [AddCommGroup W] [Module D W] (B : QuaternionModel F D) (I : Type)
local notation "J" => Free.ChooseBasisIndex ℤ (𝓞 F)
local notation "T" => (I × Fin 4 × J)

def rationalBasis : (I → D) ≃+ (T → ℚ) where
  toFun := rationalRow B I
  invFun := fun y i => B.vector fun k => (integralBasis F).equivFun.symm (fun j => y (i,k,j))
  left_inv := by
    intro x
    funext i
    change B.vector (fun k => (integralBasis F).equivFun.symm
      ((integralBasis F).equivFun (B.vector.symm (x i) k))) = x i
    simp only [LinearEquiv.symm_apply_apply,LinearEquiv.apply_symm_apply]
  right_inv := by
    intro y
    funext ⟨i,k,j⟩
    simp only [rationalRow,LinearEquiv.symm_apply_apply]
    exact congrFun ((integralBasis F).equivFun.apply_symm_apply (fun t => y (i,k,t))) j
  map_add' := by
    intro x y
    funext ⟨i,k,j⟩
    simp [rationalRow]

variable [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem rationalBasis_axis (j : T) :
    (rationalBasis B I).symm (Pi.single j 1) = embed B I (Pi.single j 1) := by
  apply (rationalBasis B I).injective
  rw [AddEquiv.apply_symm_apply]
  change _ = rationalRow B I _
  rw [rationalRow_embed]
  funext i
  simp [rationalValues,Pi.single_apply,apply_ite]

def definingAction (H : Form D W) (g : H.group) : W ≃+ W := g.val.toAddEquiv

variable {B I} {H : Form D W} {d : I → Fˣ}

set_option maxHeartbeats 600000 in
theorem defining_model (α : (B.hermitian d).group ≃* H.group)
    (f : (I → D) ≃ₗ[D] W) (inter : ∀ g x, (α g).val (f x) = f (g.val x)) :
    modelsAction (definingAction H) ((standardModel B I d).transport α.symm) := by
  let b := f.symm.toAddEquiv.trans (rationalBasis B I)
  apply modelsAction.of_entries b
  funext g a
  let t := if a.1 then g⁻¹ else g
  have eq : (if a.1 then (α.symm g)⁻¹ else α.symm g) = α.symm t := by
    unfold t
    split <;> simp
  have h (x : I → D) : f.symm (t.val (f x)) = (α.symm t).val x := by
    have u := inter (α.symm t) x
    rw [α.apply_symm_apply] at u
    rw [u,LinearEquiv.symm_apply_apply]
  change rationalMatrix B I d (α.symm g) a = rationalRow B I (f.symm
    (t.val (f ((rationalBasis B I).symm (Pi.single a.2.2 1))))) a.2.1
  rw [rationalMatrix,eq,h,rationalBasis_axis]

variable [FiniteDimensional D W] {σ : F →+* ℝ} {e : W} {a : F} {m : ℕ}
    (sig : Signature H σ e a) (law : B.NormTheorem) (dim : 3 + m = finrank D W)

theorem signature_model :
    modelsAction (definingAction H) ((standardModel B (Fin 3 ⊕ Fin m) (sig.diagonal m)).transport
      (sig.coordinates law dim).symm) := by
  obtain ⟨f,_,_,inter⟩ := sig.coordinates_spec law dim
  exact defining_model _ f inter

end
end ACSP.Arithmetic.IntegralRows
