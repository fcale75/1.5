import ACSP.HamiltonGeneration
import ACSP.IntegralNullReduction
import ACSP.HorosphereConnected

/-! # Finite generation of the arithmetic lattices in Theorem A -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Module NumberField Inversion.Index
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D V : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [DivisionRing D] [StarRing D] [Algebra F D]
    [AddCommGroup V] [Module D V] [FiniteDimensional D V]
    {B : QuaternionModel F D} {H : Form D V} {σ : F →+* ℝ} {e : V} {a : F} {m : ℕ}
    (sig : Signature H σ e a) (norm : B.NormTheorem) (dim : 3 + m = finrank D V)
    (ha : B.a = -1) (hb : B.b = -1)


include ha hb in
theorem generated_hamilton : Generated (isometryDiagonal sig norm dim) := by
  apply generated_reduce_to_degree_one sig norm dim ha hb
  intro degree
  let b := integralBasis F
  obtain ⟨s,hs⟩ := (real_bijective b).surjective σ
  have card : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F)) = 1 :=
    (finrank_eq_card_basis b).symm.trans degree
  have : Subsingleton (Free.ChooseBasisIndex ℤ (𝓞 F)) :=
    Fintype.card_le_one_iff_subsingleton.mp card.le
  let i : Fin 3 ⊕ Fin m := .inl 0
  let d := sig.diagonal m
  let τ := real b s
  have neg : τ (d i).val < 0 := by
    have he : (d i).val = a := by simp [d,i,Signature.diagonal,oneNegative]
    rw [he,show τ = σ from hs]
    exact sig.2.1
  have pos (k) (h : k ≠ i) : 0 < τ (d k).val := by
    rw [show (d k) = 1 from positive_entries _ _ _ h,Units.val_one,map_one]
    exact zero_lt_one
  apply Generated.coordinates (FiniteIsometries.diagonal B d) (sig.coordinates norm dim).symm
  apply IntegralRows.generated_of_slices B _ d s i ha hb degree neg pos
  intro r hr x _ xx
  let : Unique (F →+* ℝ) := {
    default := τ
    uniq := fun ν => by
      obtain ⟨t,rfl⟩ := (real_bijective b).surjective ν
      exact congrArg (real b) (Subsingleton.elim t s) }
  let e := Homeomorph.piUnique (RealIsometries.points B d)
  let S := {g : RealIsometries.points B d τ |
    RealIsometries.norm (B.localModel τ) (LocalIsometry.act g x i) = r}
  change IsPreconnected (e ⁻¹' S)
  apply e.isInducing.isPreconnected_image.mp
  rw [Set.image_preimage_eq _ e.surjective]
  have hd : B.definite := fun ν => by rw [ha,hb,map_neg,map_one]; constructor <;> norm_num
  exact RealIsometries.horosphere (B.localModel τ) (localDiagonal d τ) i (hd τ).1 (hd τ).2
    pos r hr x xx

end
end ACSP.Arithmetic.HamiltonSplit
