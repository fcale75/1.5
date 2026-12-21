import ACSP.IntegralRowMinimum
import ACSP.RealFrameSignature
import ACSP.OddIsometryForm

/-! # Finite generation in Theorem A over fields of degree greater than one

A second real embedding forces anisotropy over the ground field.
The bound for vectors of nonzero norm therefore applies to the whole
lattice outside the origin.
-/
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
theorem generated_anisotropic (an : ∀ x, x ≠ 0 → H.h x x ≠ 0) :
    Generated (isometryDiagonal sig norm dim) := by
  have hd : B.definite := fun τ => by rw [ha,hb,map_neg,map_one]; constructor <;> norm_num
  have sc := RealIsometries.signature_simply sig hd m
  have : SimplyConnectedSpace (RealIsometries.full B (sig.diagonal m)) :=
    RealIsometries.simply_connected_pi
  apply Generated.coordinates (FiniteIsometries.diagonal B (sig.diagonal m))
    (sig.coordinates norm dim).symm
  apply IntegralRows.anisotropic_generated B _ _ ha hb inferInstance
  obtain ⟨f,_,pair⟩ := sig.normal_form B norm dim
  intro x nx
  rw [← pair]
  exact an _ ((map_ne_zero_iff f f.injective).mpr nx)

include ha hb in
theorem generated_higher_degree (deg : 1 < finrank ℚ F) :
    Generated (isometryDiagonal sig norm dim) := by
  let b := integralBasis F
  have card : 1 < Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F)) :=
    (finrank_eq_card_basis b) ▸ deg
  have := Fintype.one_lt_card_iff_nontrivial.mp card
  obtain ⟨s,hs⟩ := (real_bijective b).surjective σ
  obtain ⟨t,nt⟩ := exists_ne s
  have ne : real b t ≠ σ := by rw [← hs]; exact (real_bijective b).injective.ne nt
  apply generated_anisotropic sig norm dim ha hb
  intro x nx hx
  have h := sig.2.2.2 (real b t) ne x nx 0 (hx.trans (map_zero _).symm)
  rw [map_zero] at h
  exact lt_irrefl _ h

include ha hb in
theorem generated_reduce_to_degree_one (fg : finrank ℚ F = 1 → Generated (isometryDiagonal sig norm dim)) :
    Generated (isometryDiagonal sig norm dim) := by
  have pos : 0 < finrank ℚ F := Module.finrank_pos
  by_cases h : finrank ℚ F = 1
  · exact fg h
  exact generated_higher_degree sig norm dim ha hb (by omega)

end
end ACSP.Arithmetic.HamiltonSplit
