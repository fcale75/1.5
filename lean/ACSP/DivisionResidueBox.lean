import ACSP.DivisionZetaNormalization
import Mathlib.MeasureTheory.Measure.Haar.DistribChar

/-! # Partition a quaternion lattice into q^4 residue classes -/
namespace ACSP.OddDivision
open MeasureTheory NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel
open WithZero IsLocalRing
open scoped Pointwise NNReal ENNReal
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {A : Type} [NormedDivisionRing A] [StarRing A] [Algebra (v.adicCompletion F) A]
    (C : QuaternionModel (v.adicCompletion F) A)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "kᵥ" => ResidueField (v.adicCompletionIntegers F)
local notation "qv" => v.asIdeal.absNorm
local notation "scalar" => Units.map (RingHom.toMonoidHom (algebraMap (v.adicCompletion F) A))

def orderBox : Set A := {x | ∀ i, C.vector.symm x i ∈ Oᵥ}

def residueBox (z : Fin 4 → kᵥ) : Set A :=
  {x | ∃ u : Fin 4 → Oᵥ, C.vector.symm x = (fun i => (u i).val) ∧
    (fun i => residue Oᵥ (u i)) = z}

theorem orderBox_union : orderBox C = ⋃ z, residueBox C z := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  · intro h
    let u : Fin 4 → Oᵥ := fun i => ⟨_,h i⟩
    exact ⟨_,u,rfl,rfl⟩
  rintro ⟨_,u,e,_⟩ i
  rw [e]
  exact (u i).property

theorem residueBox_disjoint : Pairwise (fun i j => Disjoint (residueBox C i) (residueBox C j)) := by
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro x ⟨u,e,rfl⟩ ⟨w,h,rfl⟩
  have : u = w := funext fun l => Subtype.ext (congrFun (e.symm.trans h) l)
  exact ne (by rw [this])

theorem residueBox_zero (π : Kᵥˣ) (hp : Valued.v π.val = exp (-1 : ℤ)) :
    residueBox C 0 = (scalar π) • orderBox C := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  have eq : C.vector.symm ((scalar π)⁻¹ • x) = π.inv • C.vector.symm x := by
    rw [← map_inv]
    change C.vector.symm (algebraMap Kᵥ A π.inv * x) = _
    rw [← Algebra.smul_def,map_smul]
  change _ ↔ ∀ i, C.vector.symm _ i ∈ Oᵥ
  rw [eq]
  constructor
  · rintro ⟨u,e,h⟩ i
    rw [e]
    exact (LocalGroups.Norms.uniformizer_residue v π hp (u i)).mpr (congrFun h i)
  intro h
  have int : π.val ∈ Oᵥ := by
    change Valued.v π.val ≤ 1
    rw [hp,← exp_zero (M := ℤ),exp_le_exp]
    decide
  have hx (i) : C.vector.symm x i ∈ Oᵥ := by
    have a : π.val * (π.inv * C.vector.symm x i) ∈ Oᵥ := (Oᵥ).toSubring.mul_mem int (h i)
    rwa [← mul_assoc,π.val_inv,one_mul] at a
  refine ⟨fun i => ⟨_,hx i⟩,rfl,funext fun i => ?_⟩
  exact (LocalGroups.Norms.uniformizer_residue v π hp ⟨_,hx i⟩).mp (h i)

theorem residueBox_shift (z : Fin 4 → kᵥ) :
    ∃ a : A, residueBox C z = (fun x => x - a) ⁻¹' (residueBox C 0) := by
  choose w hw using (fun i => residue_surjective (z i))
  let a := C.vector (fun i => (w i).val)
  have ea : C.vector.symm a = (fun i => (w i).val) := C.vector.symm_apply_apply _
  refine ⟨a,?_⟩
  ext x
  change x ∈ residueBox C z ↔ x - a ∈ residueBox C 0
  constructor
  · rintro ⟨u,e,h⟩
    refine ⟨u-w,?_,funext fun i => ?_⟩
    · rw [map_sub,e,ea]; rfl
    · change residue Oᵥ (u i - w i) = 0
      rw [map_sub,hw,show residue Oᵥ (u i) = z i from congrFun h i,sub_self]
  rintro ⟨u,e,h⟩
  refine ⟨u+w,?_,funext fun i => ?_⟩
  · rw [map_sub,ea] at e
    exact sub_eq_iff_eq_add.mp e
  · change residue Oᵥ (u i + w i) = z i
    rw [map_add,hw,show residue Oᵥ (u i) = 0 from congrFun h i,zero_add]

end
end ACSP.OddDivision
