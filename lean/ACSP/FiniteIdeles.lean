import ACSP.IntegralAdeles

/-! # The class set of the finite ideles of a number field -/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain HeightOneSpectrum Filter ClassSet
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]

theorem nonzero (v : Pl) (x : Adˣ) : Valued.v (x.val v) ≠ 0 :=
  Valued.v.ne_zero_iff.mpr ((IsDedekindDomain.FiniteAdeleRing.isUnit_iff.mp x.isUnit).1 v)

def val (v : Pl) : Adˣ →* Multiplicative ℤ where
  toFun x := WithZero.unzero (nonzero v x)
  map_one' := by
    apply WithZero.coe_injective
    rw [WithZero.coe_unzero,WithZero.coe_one]
    exact map_one (Valued.v : Valuation (v.adicCompletion F) _)
  map_mul' x y := by
    apply WithZero.coe_injective
    rw [WithZero.coe_unzero,WithZero.coe_mul,WithZero.coe_unzero,WithZero.coe_unzero]
    exact map_mul Valued.v (x.val v) (y.val v)

theorem coe_val (v : Pl) (x : Adˣ) :
    (val v x : WithZero (Multiplicative ℤ)) = Valued.v (x.val v) :=
  WithZero.coe_unzero _

theorem agrees (v : Pl) (a : Fˣ) :
    val v (IsDedekindDomain.FiniteAdeleRing.unitEmbedding (𝓞 F) F a) = v.valuationOfNeZero a := by
  apply WithZero.coe_injective
  rw [coe_val,valuationOfNeZero_eq,IsDedekindDomain.FiniteAdeleRing.unitEmbedding_apply,
    IsDedekindDomain.FiniteAdeleRing.algebraMap_apply,adicCompletion.valued_coe]

theorem support (x : Adˣ) : ∀ᶠ v in cofinite, val v x = 1 := by
  filter_upwards [(IsDedekindDomain.FiniteAdeleRing.isUnit_iff.mp x.isUnit).2] with v hv
  apply WithZero.coe_injective
  rw [coe_val,hv,WithZero.coe_one]

theorem integral_iff (x : Adˣ) : x.val ∈ integral F ↔ ∀ v, val v x ≤ 1 := by
  apply forall_congr'
  intro v
  rw [mem_adicCompletionIntegers,← coe_val,← WithZero.coe_one,WithZero.coe_le_coe]

theorem units_iff (x : Adˣ) : x ∈ (integral F).units ↔ ∀ v, val v x = 1 := by
  rw [Submonoid.mem_units_iff,integral_iff,integral_iff]
  simp only [map_inv,inv_le_one',← forall_and,le_antisymm_iff]

def data (F : Type) [Field F] [NumberField F] : Ideles F 𝔸ᶠ[F]ˣ where
  δ := IsDedekindDomain.FiniteAdeleRing.unitEmbedding (𝓞 F) F
  val := val
  agrees := agrees
  support := support
  compact := by
    have eq : {x : 𝔸ᶠ[F]ˣ | ∀ v, val v x = 1} = ((integral F).units : Set 𝔸ᶠ[F]ˣ) :=
      Set.ext fun x => (units_iff x).symm
    rw [eq]
    exact integral_units F

theorem classes {G : Subgroup Adˣ}
    (pos : ∀ x : Fˣ, (∀ σ : F →+* ℝ, 0 < σ x.val) →
      IsDedekindDomain.FiniteAdeleRing.unitEmbedding (𝓞 F) F x ∈ G) : CompactClasses G :=
  (data F).classes pos

end
end ACSP.FiniteIdeles
