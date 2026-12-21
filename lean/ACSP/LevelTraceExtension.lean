import ACSP.HeckeTraceLaws
import ACSP.PrimeDoubleQuotient

/-! # Trace on extending the finite coefficient field -/
namespace ACSP.Picard.Sim.Ball
open scoped TensorProduct
noncomputable section
variable {I F : Type} [Field F] {t : ℕ} [Fact t.Prime] [Fintype I]
    {B : LocalLevel t I → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module F (B q)]
    {T : LocalTower t I F B} (k : Type) [Field k] [Algebra F k]

def LevelTrace.extend (tr : LevelTrace T) : LevelTrace (T.extend k) where
  push h := (tr.push h).baseChange k
  degree := by
    intro U V e x
    induction x using TensorProduct.inductionOn with
    | tmul r y =>
      change (tr.push e).baseChange k ((T.res U V e).baseChange k (r ⊗ₜ[F] y)) = _
      rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,tr.degree]
      exact map_nsmul (TensorProduct.mk F k (B U) r) _ _
    | add _ _ ih ij => rw [map_add,map_add,ih,ij,smul_add]
  transitive := by
    intro U V W e f x
    induction x using TensorProduct.inductionOn with
    | tmul r y => simp only [LinearMap.baseChange_tmul,tr.transitive e f]
    | add _ _ ih ij => rw [map_add,map_add,map_add,ih,ij]
  deck := by
    intro q n e a ha x
    induction x using TensorProduct.inductionOn with
    | tmul r y =>
      change (tr.push (LocalLevel.mono e)).baseChange k ((T.restriction.pull (principal_deck ha n)).baseChange k (r ⊗ₜ[F] y)) = _
      simp only [LinearMap.baseChange_tmul,tr.deck e ha]
    | add _ _ ih ij => rw [map_add,map_add,map_add,ih,ij]

end
end ACSP.Picard.Sim.Ball
