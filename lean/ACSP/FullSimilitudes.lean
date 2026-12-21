import ACSP.LocalPairing
import ACSP.AmbientCosets

/-!
# The full group of adelic similitudes away from t

At primes above t both coordinates are set equal to one.
Elsewhere the matrix commutes with multiplication by √a and
preserves the form up to the rational multiplier. The level
and the topology are induced by the regular representation.
-/
namespace ACSP.Picard.Sim.Away
open NumberField IsDedekindDomain Filter Matrix Shear
open scoped NumberField.AdeleRing Matrix
noncomputable section
variable {F : Type} [Field F] [NumberField F] {a : F}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "E" => QuadraticAlgebra F a 0
variable [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local instance : NumberField E := NumberField.of_module_finite F E

namespace Local
variable (v : HeightOneSpectrum (𝓞 F)) (H : Mat (QuadraticAlgebra F a 0))
local notation "i" => algebraMap F (v.adicCompletion F)

def equations : Subgroup (Space F) :=
  Pairing.subgroup (mulAt v) (matAt v)
    ((Pairing.embed i a).mapMatrix (Matrix.scalar _ QuadraticAlgebra.omega))
    ((Pairing.embed i a).mapMatrix Hᵀ)

omit [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)] in
theorem equations_closed : IsClosed (equations v H : Set (Space F)) :=
  Pairing.closed _ _ _ _ (continuous_mulAt v) (continuous_matAt v)

theorem diagonal_equations {t : ℕ} (h : (t : 𝓞 F) ∉ v.asIdeal) (x : GU H) :
    points t a x.val ∈ equations v H := by
  let f := (Pairing.embed i a).mapMatrix (m := Fin 3)
  let g := points t a x.val
  change Commute (matAt v g).val (f (Matrix.scalar _ QuadraticAlgebra.omega)) ∧
    Pairing.dual (matAt v g).val * f Hᵀ * (matAt v g).val = (mulAt v g).val • f Hᵀ
  unfold g
  rw [entries v h,multiplier v h]
  exact Pairing.rational i x

end Local

section Closed
variable {I G R : Type} [Group G] [TopologicalSpace G] [Monoid R] [TopologicalSpace R]
    [T2Space R]

theorem closed_ker_val (f : G →* Rˣ) (c : Continuous fun x => (f x).val) :
    IsClosed (f.ker : Set G) := by
  have e : (f.ker : Set G) = {x | (f x).val = 1} := by
    ext x
    exact ⟨fun h => congrArg Units.val (show f x = 1 from h),fun h => Units.ext h⟩
  rw [e]
  exact isClosed_eq c continuous_const

theorem closed_all (f : I → Subgroup G) (c : ∀ j, IsClosed (f j : Set G)) :
    IsClosed ((⨅ j, f j : Subgroup G) : Set G) := by
  have e : ((⨅ j, f j : Subgroup G) : Set G) = ⋂ j, (f j : Set G) := by
    ext x
    simp only [Set.mem_iInter,SetLike.mem_coe,Subgroup.mem_iInf]
  rw [e]
  exact isClosed_iInter c

end Closed

open Local
def full (t : ℕ) (H : Mat (QuadraticAlgebra F a 0)) : Ambient t H where
  T :=
    (⨅ u : {u : HeightOneSpectrum (𝓞 ℚ) // (t : 𝓞 ℚ) ∈ u.asIdeal}, (scalarAt F u.val).ker) ⊓
    (⨅ v : {v : Pl // (t : 𝓞 F) ∈ v.asIdeal}, (matAt v.val).ker) ⊓
    (⨅ v : {v : Pl // (t : 𝓞 F) ∉ v.asIdeal}, equations v.val H)
  cl := ((closed_all _ fun u => closed_ker_val _ (continuous_scalarAt F u.val)).inter
    (closed_all _ fun v => closed_ker_val _ (continuous_matAt v.val))).inter
      (closed_all _ fun v => equations_closed v.val H)
  mem x :=
    ⟨⟨Subgroup.mem_iInf.mpr fun u => scalar_at_prime u.val u.property x.val,
      Subgroup.mem_iInf.mpr fun v => matrix_at_prime v.val v.property x.val⟩,
      Subgroup.mem_iInf.mpr fun v => diagonal_equations v.val H v.property x⟩

end
end ACSP.Picard.Sim.Away
