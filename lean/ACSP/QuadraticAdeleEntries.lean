import ACSP.QuadraticLocalTensor

/-! # Evaluation of quadratic adelic matrices -/
namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Shear
open scoped Matrix NumberField.AdeleRing TensorProduct
noncomputable section

open Local
variable {F : Type} [Field F] [NumberField F] {a : F}
local notation "E" => QuadraticAlgebra F a 0
local notation "A" => 𝔸ᶠ[F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "P" => HeightOneSpectrum (𝓞 ℚ)
local notation "α" => algebraMap F 𝔸ᶠ[F] a
local notation "D" => QuadraticAlgebra 𝔸ᶠ[F] (algebraMap F 𝔸ᶠ[F] a) 0
variable (v : HeightOneSpectrum (𝓞 F))
local notation "L" => v.adicCompletion F
local notation "i" => algebraMap F (v.adicCompletion F)
local notation "Q" => QuadraticAlgebra (v.adicCompletion F) (algebraMap F (v.adicCompletion F) a) 0

abbrev Raw (a : F) := 𝔸ᶠ[ℚ]ˣ ×
  GL (Fin 3) (QuadraticAlgebra 𝔸ᶠ[F] (algebraMap F 𝔸ᶠ[F] a) 0)

def toBlocks (a : F) : Raw a →* Space F :=
  (MonoidHom.id _).prodMap (onGL (algebraMap F 𝔸ᶠ[F] a))

theorem toBlocks_injective : Function.Injective (toBlocks a) := by
  intro x y h
  have e := congrArg Prod.fst h
  exact Prod.ext e (onGL_injective α (congrArg Prod.snd h))

def evalMatrix (a : F) : Raw a →* GL (Fin 3)
    (QuadraticAlgebra (v.adicCompletion F) (algebraMap F (v.adicCompletion F) a) 0) :=
  (GeneralLinearGroup.map (n := Fin 3)
    (extend (algebraMap F 𝔸ᶠ[F] a) (evalAt v))).comp (MonoidHom.snd _ _)

def evalMultiplier (m : 𝔸ᶠ[ℚ]ˣ) : L := liftScalar v (m.val (v.under (𝓞 ℚ)))

theorem at_blocks (x : Raw a) :
    matAt v (toBlocks a x) = onGL (i a) (evalMatrix v a x) := by
  apply Units.ext
  apply Matrix.ext
  intro j k
  exact (extend_block α (evalAt v) (x.2.val j k)).symm

theorem delta_at :
    (evalAt v).mapMatrix.mapMatrix (deltaMatrix α) =
      (Pairing.embed i a).mapMatrix (Matrix.scalar (Fin 3) QuadraticAlgebra.omega) := by
  rw [extend_delta]
  have e : extend a (i) QuadraticAlgebra.omega = QuadraticAlgebra.omega := by
    ext <;> simp [extend]
  apply Matrix.ext
  intro j k
  by_cases h : j = k
  · subst k
    simp only [deltaMatrix,RingHom.mapMatrix_apply,Matrix.map_apply,
      Matrix.scalar_apply,diagonal_apply_eq]
    exact (congrArg (block (i a)) e.symm).trans
      (extend_block a (i) QuadraticAlgebra.omega)
  simp [deltaMatrix,h]

theorem form_at (H : Mat E) :
    (Pairing.embed i a).mapMatrix Hᵀ =
      (block (i a)).mapMatrix ((extend a (i)).mapMatrix H)ᵀ :=
  Matrix.ext fun j k => (extend_block a (i) (H k j)).symm

theorem embeds_delta :
    (Pairing.embed i a).mapMatrix (Matrix.scalar (Fin 3) QuadraticAlgebra.omega) =
      deltaMatrix (i a) := by
  rw [← delta_at,extend_delta]
  rfl

theorem matAt_ext {X Y : Mat (Block F)}
    (h : ∀ v : Pl, (evalAt v).mapMatrix.mapMatrix X = (evalAt v).mapMatrix.mapMatrix Y) :
    X = Y := by
  refine Matrix.ext fun j k => Matrix.ext fun r s => FiniteAdeleRing.ext _ fun w => ?_
  exact congrArg (fun Z => Z j k r s) (h w)

end
end ACSP.Picard.Sim.Away.Quadratic
