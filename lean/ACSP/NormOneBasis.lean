import ACSP.QuaternionVolume
import ACSP.AdelicNormOne

/-! # Simultaneous integrality in the norm-one group -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain
open scoped NumberField.AdeleRing Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

open Matrix QuaternionVolume HeightOneSpectrum

theorem coordinates_at (B : QuaternionModel F D) (v : Pl) (y : Fin 4 → F) :
    coords (B.toLocal (algebraMap F (v.adicCompletion F)) (B.vector y)) =
      algebraMap F (v.adicCompletion F) ∘ y := by
  rw [B.local_vector]
  funext i
  fin_cases i <;> rfl

namespace LocalAlgebras
variable (J : LocalAlgebras B P)

theorem norm_one_at (x : P.norms.ν.ker) (v : Pl) :
    (J.model v (x.val v)).val * star (J.model v (x.val v)).val = 1 := by
  have h : P.norms.n v (x.val v) = 1 := by
    rw [← P.norms.at_place,MonoidHom.mem_ker.mp x.property,map_one]
  rw [← J.norm,h,Units.val_one,map_one]

def leftSL (x : P.norms.ν.ker) (v : Pl) : SpecialLinearGroup (Fin 4) (v.adicCompletion F) :=
  ⟨left (J.model v (x.val v)).val,by rw [det_left,J.norm_one_at x v]; simp⟩

theorem left_integral (x : P.norms.ν.ker) :
    ∀ᶠ v : Pl in cofinite, SplitApprox.integral v (J.leftSL x v).val := by
  have h (a : F) : ∀ᶠ v : Pl in cofinite, algebraMap F (v.adicCompletion F) a ∈
      v.adicCompletionIntegers F := (algebraMap F 𝔸ᶠ[F] a).eventually
  filter_upwards [h B.a,h B.b,J.order,x.val.eventually] with v ha hb order mem
  obtain ⟨hr,hi,hj,hk⟩ := ((order _).mp mem).1
  apply integral_left (v.adicCompletionIntegers F).toSubring ha hb
  intro i
  fin_cases i
  · exact hr
  · exact hi
  · exact hj
  · exact hk

theorem basis (x : P.norms.ν.ker) :
    ∃ s : SpecialLinearGroup (Fin 4) F, ∀ u : Fin 4 → 𝓞 F, ∀ v : Pl,
      integralCoefficients B v ((J.model v (x.val v)).val *
        B.toLocal (algebraMap F (v.adicCompletion F))
          (B.vector (s.val *ᵥ (algebraMap (𝓞 F) F ∘ u)))) := by
  obtain ⟨s,hs⟩ := SplitApprox.simultaneous _ (J.left_integral x)
  refine ⟨s,fun u v => ?_⟩
  let σ := algebraMap F (v.adicCompletion F)
  let O := (v.adicCompletionIntegers F).toSubring
  let a := (J.model v (x.val v)).val
  let y := algebraMap (𝓞 F) F ∘ u
  have ht (i) : coords (a * B.toLocal σ (B.vector (s.val *ᵥ y))) i ∈ O := by
    rw [← multiply,coordinates_at,show σ ∘ (s.val *ᵥ y) = s.val.map σ *ᵥ (σ ∘ y)
      from funext (σ.map_mulVec s.val y),mulVec_mulVec]
    exact O.sum_mem fun j _ => O.mul_mem (hs v i j) (coe_algebraMap_mem (𝓞 F) F v (u j))
  exact ⟨ht 0,ht 1,ht 2,ht 3⟩

end LocalAlgebras
end
end ACSP.Arithmetic
