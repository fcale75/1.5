import ACSP.ReductionChange
import ACSP.PrimeTopology

/-! # Matrices close to the identity at a finite place -/
namespace ACSP.Arithmetic.SLReduction
open Filter Topology Matrix IsLocalRing NumberField IsDedekindDomain
noncomputable section
attribute [local instance] Hermitian.PrimeTopology.field
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "O" => v.adicCompletionIntegers F
local notation "P" => v.adicCompletion F
local notation "M" => Matrix (Fin 2) (Fin 2)
local notation "π" => residue (v.adicCompletionIntegers F)

theorem close :
    ∀ᶠ y : M P in 𝓝 1, ∃ b : GL (Fin 2) O,
      (O).subtype.mapMatrix b.val = y ∧ (π).mapMatrix b.val = 1 := by
  have small : ∀ᶠ y : M P in 𝓝 1, ∀ i j, ‖(y - 1) i j‖ < 1 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have ct : Continuous (fun y : M P => ‖(y-1) i j‖) :=
      ((continuous_id.sub continuous_const).matrix_elem i j).norm
    exact (ct.continuousAt.eventually (gt_mem_nhds (by simp)))
  filter_upwards [small] with y hy
  have h (i j : Fin 2) : Valued.v ((y - 1) i j) < 1 :=
    Valued.toNormedField.norm_lt_one_iff.mp (hy i j)
  let a : M O := Matrix.of fun i j => ⟨(y-1) i j,(h i j).le⟩
  have e : (π).mapMatrix a = 0 := Matrix.ext fun i j => (LocalHamilton.small v _).mpr (h i j)
  have red : (π).mapMatrix (a+1) = 1 := by rw [map_add,e,map_one,zero_add]
  obtain ⟨b,hb⟩ := unit_lift (a+1) red
  refine ⟨b,?_,by rw [hb,red]⟩
  rw [hb,map_add,map_one]
  exact sub_add_cancel y 1

end
end ACSP.Arithmetic.SLReduction

