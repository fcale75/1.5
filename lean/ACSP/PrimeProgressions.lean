import ACSP.PrimeIrreducible
import ACSP.PrimeFrobenius

/-! # Qualitative Frobenius existence from prime progressions -/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain IntermediateField Hermitian Auxiliary
open RationalPlace
noncomputable section

/-- Prime progressions needed here. For every number field K, if the p-th
cyclotomic polynomial stays irreducible over K then every primitive
residue class modulo p contains arbitrarily large primes admitting
a degree-one unramified place in K. -/
def PrimeProgressions : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime],
    Irreducible (Polynomial.cyclotomic p K) → ∀ c : (ZMod p)ˣ, orderOf c = p-1 →
    ∀ b : ℕ, ∃ (q : ℕ) (_ : Fact q.Prime), b < q ∧ (q:ZMod p) = c.val ∧ Nonempty (K →+* ℚ_[q])

namespace Progression
variable {F : Type} [Field F] [NumberField F]
local notation "Ω" => AlgebraicClosure F
local notation "Pl" => HeightOneSpectrum (𝓞 F)

theorem power_at_prime {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {v : Pl} (norm : v.asIdeal.absNorm = q) (ne : p ≠ q)
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ p) {c : (ZMod p)ˣ} (class₀ : (q:ZMod p) = c.val)
    {t : Galois F} (conj : IsConj t (frobeniusAt v)) :
    hζ.autToPow F t = c := by
  have eq : hζ.autToPow F t = hζ.autToPow F (frobeniusAt v) := by
    obtain ⟨u,e⟩ := isConj_iff.mp ((hζ.autToPow F).map_isConj conj)
    rw [← e,mul_comm u,mul_inv_cancel_right]
  rw [eq]
  apply Units.ext
  apply ZMod.val_injective
  apply hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [hζ.autToPow_spec F,frobenius_power norm ne hζ,← class₀,ZMod.val_natCast]
  exact (hζ.eq_orderOf.symm ▸ pow_mod_orderOf ζ q).symm

theorem prescribed (dir : PrimeProgressions) {H : Type} [Group H] [Finite H]
    (π : Galois F →* H) (op : IsOpen (π.ker : Set (Galois F))) (g : Galois F)
    (b : ℕ) :
    ∃ v : Pl, b < v.asIdeal.absNorm ∧ ∃ t, IsConj t (frobeniusAt v) ∧ π t = π g := by
  obtain ⟨p,hp,c,ζ,hζ,E,fd,gen,act,fiber⟩ := cyclic_field π op g
  have : NumberField E := NumberField.of_module_finite F E
  obtain ⟨q,hq,gt,cls,⟨τ⟩⟩ := dir E p (irreducible E hζ gen act) c gen (max b p)
  obtain ⟨v,t,norm,conj,fix⟩ := fixed_at_embedding E τ
  have ne : p ≠ q := (lt_of_le_of_lt (le_max_right _ _) gt).ne
  exact ⟨v,by rw [norm]; exact lt_of_le_of_lt (le_max_left _ _) gt,t,conj,
    fiber t fix (power_at_prime norm ne hζ cls conj)⟩

theorem finite_class (dir : PrimeProgressions) (S : Set Pl) (fin : S.Finite)
    (N : OpenNormalSubgroup (Galois F)) (g : Galois F) :
    ∃ v ∉ S, ∃ t, IsConj t (frobeniusAt v) ∧ g⁻¹*t ∈ N := by
  obtain ⟨b,hb⟩ := (fin.image (fun v => v.asIdeal.absNorm)).exists_le
  let K := N.toOpenSubgroup.toSubgroup
  have : K.Normal := N.isNormal'
  have op := N.toOpenSubgroup.isOpen
  have : Finite (Galois F ⧸ K) := K.quotient_finite_of_isOpen op
  obtain ⟨v,gt,t,c,e⟩ := prescribed dir (QuotientGroup.mk' K)
    (by rw [QuotientGroup.ker_mk']; exact op) g b
  exact ⟨v,fun h => gt.not_ge (hb _ ⟨v,h,rfl⟩),t,c,(QuotientGroup.eq.mp e.symm : g⁻¹*t ∈ K)⟩

def primes (dir : PrimeProgressions) (F : Type) [Field F] [NumberField F] :
    FrobeniusPlaces F where
  frob := frobeniusAt
  chebotarev := finite_class dir
  embed v := (embeddingAt v).toRingHom
  base v x := (embeddingAt v).commutes x
  lift := localAt
  action := embedding_action

theorem primes_arithmetic (dir : PrimeProgressions) :
    (primes dir F).arithmetic := fun v => (arithmetic_lift v).choose_spec

end Progression
end
end ACSP.FiniteIdeles
