import ACSP.OddTowerFrameSimilarity
import ACSP.OddTowerAllBases

/-! Test the away normalizer on the original Hermitian space. -/
namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain HeightOneSpectrum
open Topology Filter HamiltonSplit Sp
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D]
    [StarRing D] [Algebra F D] {B : QuaternionModel F D}
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
open Kernel OddDivision
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
variable [IsTotallyReal F] {d : Fin 3 ⊕ I → Fˣ}
    {σ : F →+* ℝ} {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {A : LocalAlgebras B P}

open Sp.Parameter.Depth


variable {W : Type} [AddCommGroup W] [Module D W] {H : Form D W}
set_option maxHeartbeats 2300000

def oddMultiplier (α : H.group ≃* (B.hermitian d).group) (v : OddPlace F)
    (U : OpenSubgroup ((groups B d).factor v.val).proj.ker) : Prop :=
  ∃ (s : Fˣ) (t : ℤ) (T : W ≃ₗ[D] W)
    (sim : ∀ x y, H.h (T x) (T y) = s.val • H.h x y),
    Valued.v (algebraMap F (FieldAt v) s.val) = WithZero.exp (-t) ∧ t % 2 = 1 ∧
    ∀ x, ((groups B d).factor v.val).away
      (diagonal B d (α (H.similarityAction T sim x))) ∈ U ↔
      ((groups B d).factor v.val).away (diagonal B d (α x)) ∈ U

omit [IsTotallyReal F] in
theorem normal_in_coordinates (α : (B.hermitian d).group ≃* H.group)
    (f : ((Fin 3 ⊕ I) → D) ≃ₗ[D] W)
    (iso : ∀ x y, H.h (f x) (f y) = (B.hermitian d).h x y)
    (act : ∀ g x, (α g).val (f x) = f (g.val x))
    (v : OddPlace F) (U : OpenSubgroup ((groups B d).factor v.val).proj.ker)
    (old : oddMultiplier (B := B) (d := d) (H := H) α.symm v U) :
    oddSimilitude (B := B) (d := d) v U := by
  obtain ⟨s,t,T,h,val,odd,norm⟩ := old
  obtain ⟨R,hr,eq⟩ := Form.similarity_in_frame f iso α act T h
  refine ⟨s,t,R,hr,val,odd,fun x => ?_⟩
  have key := norm (α x)
  rw [← eq,α.symm_apply_apply,α.symm_apply_apply] at key
  exact key

end
end ACSP.Arithmetic.FiniteIsometries
