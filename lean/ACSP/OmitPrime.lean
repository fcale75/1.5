import ACSP.AdeleBlocks

/-!
# Setting the components over t equal to one

The same central idempotent works for scalars and for matrices.
-/
namespace ACSP.Picard.Sim.Away
open NumberField IsDedekindDomain HeightOneSpectrum Filter Topology Matrix Arithmetic
open scoped NumberField.AdeleRing Matrix
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "A" => 𝔸ᶠ[F]

open scoped Classical in
def outside (F : Type) [Field F] [NumberField F] (t : ℕ) : 𝔸ᶠ[F] :=
  RestrictedProduct.mk (fun v : HeightOneSpectrum (𝓞 F) =>
    if (t : 𝓞 F) ∈ v.asIdeal then 0 else 1)
      (Eventually.of_forall fun v => by
        split
        · exact (v.adicCompletionIntegers F).zero_mem
        exact (v.adicCompletionIntegers F).one_mem)

variable {t : ℕ}

theorem at_prime (v : Pl) (h : (t : 𝓞 F) ∈ v.asIdeal) : outside F t v = 0 :=
  ite_eq_left h

theorem at_other (v : Pl) (h : (t : 𝓞 F) ∉ v.asIdeal) : outside F t v = 1 :=
  ite_eq_right h

theorem idempotent (F : Type) [Field F] [NumberField F] (t : ℕ) :
    outside F t * outside F t = outside F t := by
  apply FiniteAdeleRing.ext
  intro v
  change outside F t v * outside F t v = outside F t v
  by_cases h : (t : 𝓞 F) ∈ v.asIdeal
  · rw [at_prime v h,zero_mul]
  rw [at_other v h,one_mul]

section
variable {S R B : Type} [CommRing S] [Ring R] [Algebra S R] [Monoid B]

def cut (e : S) (h : e * e = e) (f : B →* R) : B →* R where
  toFun x := e • f x + (1-e) • (1:R)
  map_one' := by rw [map_one,← add_smul,add_sub_cancel,one_smul]
  map_mul' x y := by
    have he : e * (1-e) = 0 := by rw [mul_sub,mul_one,h,sub_self]
    have ha : (1-e) * e = 0 := (mul_comm _ _).trans he
    have hb : (1-e) * (1-e) = 1-e := by rw [mul_sub,mul_one,ha,sub_zero]
    simp only [map_mul,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_add,smul_smul,
      h,he,ha,hb,zero_smul,add_zero,zero_add,mul_one,one_mul]

end

def scalar (F : Type) [Field F] [NumberField F] (t : ℕ) : Fˣ →* 𝔸ᶠ[F]ˣ :=
  Units.map (cut (outside F t) (idempotent F t) (algebraMap F 𝔸ᶠ[F]).toMonoidHom)

theorem scalar_other (v : Pl) (h : (t : 𝓞 F) ∉ v.asIdeal) (x : Fˣ) :
    (scalar F t x).val v = algebraMap F (v.adicCompletion F) x.val := by
  change outside F t v * (algebraMap F (v.adicCompletion F) x.val) +
    (1 - outside F t v) * 1 = _
  rw [at_other v h,one_mul,sub_self,zero_mul,add_zero]

end
end ACSP.Picard.Sim.Away
