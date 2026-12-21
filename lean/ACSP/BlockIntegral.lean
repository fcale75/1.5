import ACSP.BlockAtPrime
import ACSP.ProductInclusion

/-! # Integral isometries in the first block -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Sp Topology NumberField IsDedekindDomain Filter Module
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation

variable {F D I J : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {a : I → Fˣ} {d : I ⊕ J → Fˣ}
    {M N : LocalGroups (HeightOneSpectrum (𝓞 F))} {t : ℕ} [Fact t.Prime]
local notation "Pl" => HeightOneSpectrum (𝓞 F)

namespace IsometryFactors
variable (S : IsometryFactors B (d ∘ Sum.inl) M) (T : IsometryFactors B d N)
    (v : HeightOneSpectrum (𝓞 F))
local notation "ι" => algebraMap F (v.adicCompletion F)
local notation "Dᵥ" => B.completed v
local notation "C" => B.localModel (algebraMap F (v.adicCompletion F))
local notation "aᵥ" => localDiagonal d (algebraMap F (v.adicCompletion F))

theorem block_integral (g : M.G v) :
    T.integral v (S.block T v g) ↔ S.integral v g := by
  have first (i : I) :
      Pi.basisFun Dᵥ (I ⊕ J) (.inl i) ∘ Sum.inl = Pi.basisFun Dᵥ I i := by
    funext j
    simp [Pi.basisFun_apply,Pi.single_apply]
  have second (j : J) :
      Pi.basisFun Dᵥ (I ⊕ J) (.inr j) ∘ Sum.inl = (0 : I → Dᵥ) := by
    funext i
    simp [Pi.basisFun_apply]
  have left (i : I ⊕ J) (j : I) :
      (T.model v (S.block T v g)).val (Pi.basisFun Dᵥ (I ⊕ J) i) (.inl j) =
        (S.model v g).val (Pi.basisFun Dᵥ (I ⊕ J) i ∘ Sum.inl) j := by
    rw [S.block_apply]
    rfl
  constructor
  · intro h i j
    have a := h (.inl i) (.inl j)
    rwa [left,first] at a
  intro h i j
  cases j with
  | inl j =>
    rw [left]
    cases i with
    | inl i => rw [first]; exact h i j
    | inr i => rw [second,map_zero]; exact LocalAlgebras.integral_zero _
  | inr j =>
    rw [S.block_apply]
    change integralCoefficients B v (Pi.basisFun Dᵥ (I ⊕ J) i (.inr j))
    rw [Pi.basisFun_apply,Pi.single_apply]
    split
    · exact LocalAlgebras.integral_one _
    exact LocalAlgebras.integral_zero _

def inclusion (s : S.standard) (t : T.standard) : LocalGroups.Inclusion M N where
  b := S.block T
  ct := S.block_continuous T
  inj := S.block_injective T
  cp w _ h := (S.block_closed T w).isCompact_preimage h
  standard := by
    filter_upwards [s,t] with w h k
    intro g
    rw [k,h,← map_inv,S.block_integral T,S.block_integral T]

theorem diagonal_block (s : S.standard) (t : T.standard)
    (g : (B.hermitian (d ∘ Sum.inl)).group) :
    (S.inclusion T s t).hom (S.diagonal s g) = T.diagonal t (B.block d g) := by
  apply RestrictedProduct.ext
  exact fun w => S.rational_block T w g

end IsometryFactors
end
end ACSP.Arithmetic
