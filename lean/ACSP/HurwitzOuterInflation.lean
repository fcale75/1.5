import ACSP.HurwitzOuterReductions

/-! # The three integral lifts imply injectivity of inflation -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
open Sp FiniteModel FiniteModel.Blocks Inflation
variable {G : Type} [Group G]

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K 2]
    (C : CentralQuotient (ZMod p) G) (W : Formulas (ZMod p) K)

theorem outer_inflation (count : OrderFormula (ZMod p))
    (r : Linear →* GroupSp (Fin 3) (ZMod p)) {a b : Linear}
    (images : OuterImages r a b) (ca : Commute outerSign a) (cb : Commute outerSign b)
    {X : Type} [Group X] (lift : Linear →* X) (red : X →* G)
    (comp : ∀ g, red (lift g) = C.π (r g)) :
    InjectiveTwo (simpleAction C W) red := by
  obtain ⟨z,ha,hb⟩ := images
  apply inflation_criterion C red (lift outerSign) W count
  · rw [comp,z]
  · intro t
    refine ⟨lift (a ^ (-(2*t)).val),(ca.pow_right _).map lift,?_⟩
    rw [comp,map_pow,ha,← map_pow,first_power]
  refine ⟨lift (a*b*a),((ca.mul_right cb).mul_right ca).map lift,?_⟩
  rw [comp,map_mul r,map_mul r,ha,hb,← map_mul,← map_mul,exchange_word]

def liftWords (cover : HoroballCover) : Linear →* H :=
  (MulEquiv.ofBijective wordMap (word_bijective cover)).symm.toMonoidHom.comp project

theorem recover_linear (cover : HoroballCover) (g : Linear) :
    wordMap (liftWords cover g) = project g :=
  (MulEquiv.ofBijective wordMap (word_bijective cover)).apply_symm_apply (project g)

end
end ACSP.Hurwitz.Arithmetic
