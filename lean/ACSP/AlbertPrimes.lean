import ACSP.CompletionComparison
import ACSP.SplitPrime

/-!
# Two distinct odd places for the Albert argument

Embed F at one large rational prime, then embed F(√−d) at a
larger one. At the second place the rotation acts through a split
torus. Both places can be chosen of degree one.
-/
namespace ACSP.Cayley.Double
open NumberField IsDedekindDomain IntermediateField Auxiliary Hermitian
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] (d : Fˣ)
local notation "Pl" => HeightOneSpectrum (𝓞 F)

theorem rotation_prime (n : ℕ) :
    ∃ (t : ℕ) (_ : Fact t.Prime), n < t ∧
      ∃ (σ : F →+* ℚ_[t]) (x : ℚ_[t]), x^2 = -σ d.val := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap F (AlgebraicClosure F) (-d.val)) (by decide : 0 < 2)
  let L := F⟮a⟯
  let _ : FiniteDimensional F L :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic (R := F) a).isIntegral
  let _ : NumberField L := NumberField.of_module_finite F L
  let y : L := ⟨a,mem_adjoin_simple_self F a⟩
  have eq : y^2 = algebraMap F L (-d.val) := by
    apply Subtype.ext
    exact ha
  obtain ⟨t,pt,gt,⟨τ⟩⟩ := large_embedding L n
  refine ⟨t,pt,gt,τ.toRingHom.comp (algebraMap F L),τ y,?_⟩
  rw [← map_pow,eq,map_neg,map_neg]
  rfl

structure AlbertPrimes (d : Fˣ) (n : ℕ) where
  w : Pl
  z : Pl
  p : ℕ
  q : ℕ
  prime : p.Prime
  prime' : q.Prime
  large : max n 2 < p
  larger : p < q
  over : (p : 𝓞 F) ∈ w.asIdeal
  over' : (q : 𝓞 F) ∈ z.asIdeal
  odd : (2 : 𝓞 F) ∉ w.asIdeal
  odd' : (2 : 𝓞 F) ∉ z.asIdeal
  distinct : w ≠ z
  root : z.adicCompletion F
  square : root^2 = -algebraMap F (z.adicCompletion F) d.val

private theorem odd_of_large {t : ℕ} [Fact t.Prime] (σ : F →+* ℚ_[t]) (large : 2 < t) :
    (2 : 𝓞 F) ∉ (EmbeddingPrime.place σ).asIdeal := by
  intro h
  have dvd := (EmbeddingPrime.nat_mem σ 2).mp (by rw [Nat.cast_ofNat]; exact h)
  exact (not_le_of_gt large) (Nat.le_of_dvd (by decide) dvd)

theorem albert_primes (n : ℕ) : Nonempty (AlbertPrimes d n) := by
  obtain ⟨p,hp,big,⟨ι⟩⟩ := large_embedding F (max n 2)
  obtain ⟨q,hq,bigger,σ,x,hx⟩ := rotation_prime d p
  obtain ⟨e,_,_,eq⟩ := PrimeTopology.padic σ
  have two := (le_max_right n 2).trans_lt big
  refine ⟨⟨_,_,p,q,hp.out,hq.out,big,bigger,EmbeddingPrime.over ι.toRingHom,
    EmbeddingPrime.over σ,odd_of_large _ two,odd_of_large _ (two.trans bigger),
    EmbeddingPrime.disjoint _ _ bigger.ne,e.symm x,?_⟩⟩
  apply e.injective
  rw [map_pow,RingEquiv.apply_symm_apply,map_neg,eq,hx]

end
end ACSP.Cayley.Double
