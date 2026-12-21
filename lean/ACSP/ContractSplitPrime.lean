import ACSP.QuadraticSplitField

/-! # The prime over two specified by an embedding in the base completion -/
namespace ACSP.TwoLines
open NumberField IsDedekindDomain HeightOneSpectrum Auxiliary Arithmetic FiniteIdeles
noncomputable section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    {v : HeightOneSpectrum (𝓞 F)}
local notation "K" => v.adicCompletion F
local notation "O" => v.adicCompletionIntegers F
local notation "ι" => algebraMap (𝓞 L) L
attribute [local instance] Hermitian.PrimeTopology.charZero

namespace SplitEmbedding
variable (f : L →+* v.adicCompletion F) (two : (2 : 𝓞 F) ∈ v.asIdeal)


omit [NumberField L] in
theorem integral (a : 𝓞 L) : Valued.v (f ((ι) a)) ≤ 1 := by
  have h : IsIntegral (O) (f ((ι) a)) :=
    IsIntegral.map_of_comp_eq (algebraMap ℤ (O)) f (Subsingleton.elim _ _) (RingOfIntegers.isIntegral_coe a)
  obtain ⟨x,hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  rw [← hx]
  exact x.property

def integers : 𝓞 L →+* (O) :=
  (f.comp (ι)).codRestrict (O) (fun x => integral f x)

def ideal := (IsLocalRing.maximalIdeal (O)).comap (integers f)

omit [NumberField L] in
theorem mem (a : 𝓞 L) : a ∈ ideal f ↔ ‖f ((ι) a)‖ < 1 := by
  rw [ideal,Ideal.mem_comap,← IsLocalRing.residue_eq_zero_iff,LocalHamilton.small,
    Valued.toNormedField.norm_lt_one_iff]
  rfl

include two in
theorem small : ‖(2 : K)‖ < 1 := by
  have h : ‖algebraMap F (K) (algebraMap (𝓞 F) F 2)‖ < 1 :=
    (FinitePlace.norm_lt_one_iff_mem F v (2 : 𝓞 F)).mpr two
  rwa [map_ofNat,map_ofNat] at h

include two in
omit [NumberField L] in
theorem over : (2 : 𝓞 L) ∈ ideal f := by
  rw [mem,map_ofNat,map_ofNat]
  exact small two

def place (two : (2 : 𝓞 F) ∈ v.asIdeal) : HeightOneSpectrum (𝓞 L) where
  asIdeal := ideal f
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := by
    intro eq
    have h := over f two
    rw [eq,Ideal.mem_bot] at h
    exact two_ne_zero h

omit [NumberField L] in
theorem unit (d : 𝓞 L) (h : d ∉ ideal f) : ‖f ((ι) d)‖ = 1 :=
  le_antisymm (Valued.toNormedField.norm_le_one_iff.mpr (integral f d))
    (le_of_not_gt fun e => h ((mem f d).mpr e))

include two in
theorem separate {g : L →+* (K)} {x : L} (h : 1 < ‖f x‖) (k : ‖g x‖ < 1) :
    place f two ≠ place g two := by
  intro e
  obtain ⟨a,d,hd|hd⟩ := (place f two).exists_primeCompl_mul_eq_or_mul_eq x
  · have eq := congrArg (fun y => ‖f y‖) hd
    simp only [map_mul,norm_mul,unit f d.val d.property,mul_one] at eq
    exact h.not_ge (eq.trans_le (Valued.toNormedField.norm_le_one_iff.mpr (integral f a)))
  · have out : d.val ∉ (place g two).asIdeal := e ▸ (show d.val ∉ (place f two).asIdeal from d.property)
    have eq := congrArg (fun y => ‖g y‖) hd
    simp only [map_mul,norm_mul,unit g d.val out] at eq
    exact k.not_ge (eq.symm.trans_le (mul_le_of_le_one_right (norm_nonneg _)
      (Valued.toNormedField.norm_le_one_iff.mpr (integral g a))))
end SplitEmbedding
end
end ACSP.TwoLines
