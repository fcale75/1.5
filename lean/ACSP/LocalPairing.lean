import ACSP.RationalPairing
import ACSP.UnderCompletion

/-!
# The local equations at each finite place

Read the multiplier at the prime of the rational field under v.
Read the matrix at v itself. These are continuous maps, and the
rational points away from t satisfy the local similitude equation.
-/
namespace ACSP.Picard.Sim.Away
open NumberField IsDedekindDomain Filter Matrix Shear Hermitian
open scoped NumberField.AdeleRing Matrix
noncomputable section
namespace Local
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "L" => v.adicCompletion F
local notation "w" => v.under (𝓞 ℚ)
local notation "p" => IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ (v.under (𝓞 ℚ))
local notation "i" => algebraMap F (v.adicCompletion F)

def evalAt : 𝔸ᶠ[F] →+* L where
  toFun x := x v
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem continuous_evalAt : Continuous (evalAt v) := by
  let R := fun s : HeightOneSpectrum (𝓞 F) => s.adicCompletion F
  let O := fun s : HeightOneSpectrum (𝓞 F) => (s.adicCompletionIntegers F : Set (R s))
  exact RestrictedProduct.continuous_eval (R := R) (A := O) (𝓕 := cofinite) v

def liftScalar : p →+* L := (PrimeTopology.extend_under (K := ℚ) v).choose

def scalarAt (F : Type) [Field F] [NumberField F] (u : HeightOneSpectrum (𝓞 ℚ)) :
    Space F →* (u.adicCompletion ℚ)ˣ :=
  (Units.map (evalAt u).toMonoidHom).comp (MonoidHom.fst _ _)

def mulAt : Space F →* (v.adicCompletion F)ˣ :=
  (Units.map (liftScalar v).toMonoidHom).comp (scalarAt F (w))

def matAt : Space F →* GL (Fin 3) (Matrix (Fin 2) (Fin 2) L) :=
  (Units.map (evalAt v).mapMatrix.mapMatrix.toMonoidHom).comp (MonoidHom.snd _ _)

theorem continuous_scalarAt (F : Type) [Field F] [NumberField F] (u : HeightOneSpectrum (𝓞 ℚ)) :
    Continuous fun x => (scalarAt F u x).val :=
  (continuous_evalAt u).comp (Units.continuous_val.comp continuous_fst)

theorem continuous_mulAt : Continuous fun x => (mulAt v x).val :=
  (PrimeTopology.extend_under (K := ℚ) v).choose_spec.1.comp (continuous_scalarAt F (w))

theorem continuous_matAt : Continuous fun x => (matAt v x).val := by
  refine continuous_matrix fun r s => continuous_matrix fun k l => ?_
  have c : Continuous (fun x : Space F => x.2.val) := Units.continuous_val.comp continuous_snd
  exact (continuous_evalAt v).comp ((c.matrix_elem r s).matrix_elem k l)

variable {t : ℕ} {a : F}
local notation "E" => QuadraticAlgebra F a 0

theorem multiplier (h : (t : 𝓞 F) ∉ v.asIdeal) (g : ℚˣ × GL (Fin 3) E) :
    (mulAt v (points t a g)).val = i (algebraMap ℚ F g.1.val) := by
  change liftScalar v ((scalar ℚ t g.1).val (w)) = _
  rw [scalar_other (w) (under_away v h)]
  exact (PrimeTopology.extend_under (K := ℚ) v).choose_spec.2 _

theorem entries (h : (t : 𝓞 F) ∉ v.asIdeal) (g : ℚˣ × GL (Fin 3) E) :
    (matAt v (points t a g)).val = (Pairing.embed i a).mapMatrix g.2.val := by
  refine Matrix.ext fun r s => Matrix.ext fun k l => ?_
  exact entry_other v h g.2 r s k l

theorem scalar_at_prime (u : HeightOneSpectrum (𝓞 ℚ)) (h : (t : 𝓞 ℚ) ∈ u.asIdeal) (g : ℚˣ × GL (Fin 3) E) :
    scalarAt F u (points t a g) = 1 := by
  apply Units.ext
  change outside ℚ t u * algebraMap ℚ (u.adicCompletion ℚ) g.1.val +
    (1 - outside ℚ t u) * 1 = 1
  rw [at_prime u h,zero_mul,zero_add,sub_zero,one_mul]

theorem matrix_at_prime (h : (t : 𝓞 F) ∈ v.asIdeal) (g : ℚˣ × GL (Fin 3) E) :
    matAt v (points t a g) = 1 := by
  apply Units.ext
  change (evalAt v).mapMatrix.mapMatrix (blocks t a g.2).val = 1
  rw [← map_one (evalAt v).mapMatrix.mapMatrix]
  refine Matrix.ext fun r s => Matrix.ext fun k l => ?_
  change (blocks t a g.2).val r s k l v = (1 : Mat (Block F)) r s k l v
  rw [entry]
  change outside F t v * algebraMap F (v.adicCompletion F) (regular a (g.2.val r s) k l) +
    (1 - outside F t v) * (1 : Mat (Block F)) r s k l v = _
  rw [at_prime v h,zero_mul,zero_add,sub_zero,one_mul]

end Local

end
end ACSP.Picard.Sim.Away
