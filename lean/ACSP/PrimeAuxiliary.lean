import ACSP.CyclotomicAtPlaces
import ACSP.ArithmeticPrimes
import ACSP.LocalEmbedding

/-! # An auxiliary prime for a cyclic Frobenius condition -/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain IntermediateField Hermitian Auxiliary
open RationalPlace
noncomputable section
namespace Progression
variable {F : Type} [Field F] [NumberField F]
local notation "Ω" => AlgebraicClosure F
local notation "Pl" => HeightOneSpectrum (𝓞 F)

variable {p n : ℕ} [hp : Fact p.Prime]

/-- A prime over which the n-th roots already lie in the ground local
field has residue cardinality one modulo n, provided p does not divide n. -/
theorem residue_order (hn : n ≠ 0) (lt : n < p) {x : ℚ_[p]} (h : IsPrimitiveRoot x n) :
    n ∣ p-1 := by
  have ux := unit_norm hn h.pow_eq_one
  let y : ℤ_[p] := ⟨x,ux.le⟩
  have small (z : ℤ_[p]) (hz : PadicInt.toZMod z = 0) : ‖(z : ℚ_[p])‖ < 1 := by
    rw [← RingHom.mem_ker,PadicInt.ker_toZMod] at hz
    exact PadicInt.mem_nonunits.mp hz
  have ny : PadicInt.toZMod y ≠ 0 := fun e => (small _ e).ne ux
  have eq := ZMod.pow_card_sub_one_eq_one ny
  have bound := small (y^(p-1)-1) (by rw [map_sub,map_pow,map_one,eq,sub_self])
  rw [PadicInt.coe_sub,PadicInt.coe_pow,PadicInt.coe_one] at bound
  have unit : ‖(n:ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr
    (hp.out.coprime_iff_not_dvd.mpr (fun d => lt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) d)))
  exact h.dvd_of_pow_eq_one _ (separate unit (by rw [← pow_mul,mul_comm,pow_mul,h.pow_eq_one,one_pow])
    (one_pow _) bound)

/-- Arrange a local embedding and the desired divisibility simultaneously,
by adjoining a primitive root before choosing the prime. -/
theorem auxiliary (E : Type) [Field E] [NumberField E] (hn : n ≠ 0) :
    ∃ (p : ℕ) (_ : Fact p.Prime), n ∣ p-1 ∧ Nonempty (E →+* ℚ_[p]) := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨x,hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure E) n
  let L := E⟮x⟯
  have : FiniteDimensional E L := adjoin.finiteDimensional (Algebra.IsSeparable.isIntegral E x)
  have : NumberField L := NumberField.of_module_finite E L
  obtain ⟨p,prime,gt,⟨τ⟩⟩ := large_embedding L n
  let y : L := ⟨x,mem_adjoin_simple_self E x⟩
  have hy : IsPrimitiveRoot y n :=
    (IsPrimitiveRoot.map_iff_of_injective L.val.injective).mp hx
  exact ⟨p,prime,residue_order hn gt (hy.map_of_injective τ.injective),
    ⟨τ.toRingHom.comp (algebraMap E L)⟩⟩

end Progression
end
end ACSP.FiniteIdeles
