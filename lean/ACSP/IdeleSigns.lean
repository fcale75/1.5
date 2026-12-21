import ACSP.IdeleTopology
import ACSP.FiniteIdeles
import ACSP.IdeleProduct

/-! # All finite signs form a compact group of exponent two -/
namespace ACSP.FiniteIdeles
open Topology Filter NumberField IsDedekindDomain
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)

open scoped NumberField.AdeleRing
local notation "Ad" => 𝔸ᶠ[F]

def signGroup (F : Type) [Field F] [NumberField F] : Subgroup (𝔸ᶠ[F]ˣ) :=
  (powMonoidHom (α := 𝔸ᶠ[F]ˣ) 2).ker

theorem sign_square (x : signGroup F) : x.val ^ 2 = 1 := x.property

instance compact_signGroup : CompactSpace (signGroup F) := by
  have := separated F
  have cl : IsClosed (signGroup F : Set Adˣ) :=
    isClosed_eq (continuous_id.pow 2) continuous_const
  apply isCompact_iff_compactSpace.mp
  apply (integral_units F).of_isClosed_subset cl
  intro x hx
  apply (units_iff x).mpr
  intro v
  have h : (val v x)^2 = 1 := by rw [← map_pow,show x^2 = 1 from hx,map_one]
  rcases lt_trichotomy (val v x) 1 with l|e|g
  · exact False.elim ((pow_lt_one' l (by decide : 2 ≠ 0)).ne h)
  · exact e
  exact False.elim ((one_lt_pow' g (by decide : 2 ≠ 0)).ne' h)

theorem isolated_sign (v : Pl) :
    ∃ a : signGroup F, component v a.val = -1 ∧ ∀ w, w ≠ v → component w a.val = 1 := by
  classical
  let f := Pi.mulSingle (M := fun q : Pl => (q.adicCompletion F)ˣ) v (-1)
  let y : Product F := RestrictedProduct.mk f (by
    filter_upwards [eventually_cofinite_ne v] with w ne
    change f w ∈ localUnits w
    rw [show f w = 1 from Pi.mulSingle_eq_of_ne ne _]
    exact (localUnits w).one_mem)
  let a := (coordinates F).symm y
  have ha (q : Pl) : component q a = f q := by
    rw [← coordinates_apply,show coordinates F a = y from (coordinates F).apply_symm_apply _]
    rfl
  have one : a^2 = 1 := by
    apply (coordinates F).injective
    apply RestrictedProduct.ext
    intro w
    rw [coordinates_apply,coordinates_apply,map_one,map_pow,ha]
    by_cases h : w = v
    · subst w
      rw [show f v = -1 from Pi.mulSingle_eq_same _ _,neg_sq,one_pow]
    rw [show f w = 1 from Pi.mulSingle_eq_of_ne h _,one_pow]
  exact ⟨⟨a,one⟩,(ha v).trans (Pi.mulSingle_eq_same _ _),fun w ne =>
    (ha w).trans (Pi.mulSingle_eq_of_ne ne _)⟩

end
end ACSP.FiniteIdeles

