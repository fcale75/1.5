import ACSP.MissingNormPattern
import ACSP.RayClasses
import ACSP.QuadraticSeparation

/-! # A finite idele quotient for the quadratic norm problem

Use norms at S and units elsewhere. The principal ideles to divide
out are positive just at the real places that become complex.
-/
namespace ACSP.QuadraticForms
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles Filter Hecke
open scoped NumberField.AdeleRing Classical
variable {F : Type} [Field F] [NumberField F] {d : F}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]ˣ
local notation "E" => QuadraticAlgebra F d 0
local notation "K" v:max => HeightOneSpectrum.adicCompletion F v
local notation "ιv" v:max => algebraMap F (HeightOneSpectrum.adicCompletion F v)
variable {S : Set (HeightOneSpectrum (𝓞 F))} {q : HeightOneSpectrum (𝓞 F)}

def positiveAtComplex (d : F) : Subgroup Fˣ where
  carrier := {a | ∀ σ : F →+* ℝ, σ d < 0 → 0 < σ a.val}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb σ h => by
    rw [Units.val_mul,map_mul]
    exact mul_pos (ha σ h) (hb σ h)
  inv_mem' := fun {a} ha σ h => by
    rw [Units.val_inv_eq_inv_val,map_inv₀]
    exact inv_pos.mpr (ha σ h)

def normLevel (d : F) (S : Set (HeightOneSpectrum (𝓞 F))) : Subgroup Ad where
  carrier := {x | (∀ v ∈ S, component v x ∈ binaryGroup ((ιv v) d)) ∧
    ∀ v ∉ S, val v x = 1}
  one_mem' := by simp
  mul_mem' := fun {x y} hx hy => ⟨fun v hv => by
    rw [map_mul]
    exact (binaryGroup _).mul_mem (hx.1 v hv) (hy.1 v hv),
    fun v hv => by rw [map_mul,hx.2 v hv,hy.2 v hv,one_mul]⟩
  inv_mem' := fun {x} hx => ⟨fun v hv => by
    rw [map_inv]
    exact (binaryGroup _).inv_mem (hx.1 v hv),
    fun v hv => by rw [map_inv,hx.2 v hv,inv_one]⟩

def normRay (d : F) (S : Set (HeightOneSpectrum (𝓞 F))) : Subgroup Ad :=
  (positiveAtComplex d).map (data F).δ ⊔ normLevel d S

theorem normRay.open_group (d : F) (fin : S.Finite) :
    IsOpen (normRay d S : Set Ad) := by
  apply (normRay d S).isOpen_of_mem_nhds (g := 1)
  apply mem_of_superset ((test_open fin).mem_nhds (testGroup S).one_mem)
  intro x hx
  apply (le_sup_right : normLevel d S ≤ normRay d S)
  refine ⟨fun v hv => ?_,fun v _ => (units_iff _).mp hx.1 v⟩
  obtain ⟨r,e⟩ := (isSquare_iff_exists_sq _).mp (hx.2 v hv)
  rw [e]
  exact (binary_mem _ _).mpr ⟨r.val,0,by simp [Units.val_pow_eq_pow_val]⟩

theorem principal_adjust (pr : PrincipalAway S) (x : Ad) :
    ∃ a : Fˣ, ∀ v ∉ S, val v ((data F).δ a) = val v x := by
  have h : ∀ᶠ v in cofinite, (val v x).toAdd = 0 := by
    filter_upwards [support x] with v hv
    rw [hv]
    rfl
  obtain ⟨a,ha⟩ := pr _ h
  refine ⟨a,fun v hv => ?_⟩
  exact (agrees v a).trans (congrArg Multiplicative.ofAdd (ha v hv))

theorem normRay.squares (d : F) (pr : PrincipalAway S) (x : Ad) :
    x^2 ∈ normRay d S := by
  obtain ⟨a,ha⟩ := principal_adjust pr x
  have pos : a^2 ∈ positiveAtComplex d := by
    intro σ _
    rw [Units.val_pow_eq_pow_val,map_pow]
    exact sq_pos_of_ne_zero ((map_ne_zero σ).mpr a.ne_zero)
  refine Subgroup.mem_sup.mpr ⟨_,⟨a^2,pos,rfl⟩,(x / (data F).δ a)^2,?_,?_⟩
  · refine ⟨fun v _ => ?_,fun v hv => by rw [map_pow,map_div,ha v hv,div_self',one_pow]⟩
    rw [map_pow]
    exact (binary_mem _ _).mpr ⟨(component v (x / (data F).δ a)).val,0,by simp [Units.val_pow_eq_pow_val]⟩
  rw [map_pow,← mul_pow,mul_div_cancel]

end
end ACSP.QuadraticForms
