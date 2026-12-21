import ACSP.FrameSubgroup

/-!
# Nearby special unitary groups in fixed symplectic coordinates

At a split place, all sufficiently close orthogonal frames give
conjugates of the special linear Levi by elements arbitrarily close
to the identity. No square roots of rational scalars are required.
-/
namespace ACSP.Hermitian.QuaternionModel.Place
open Module Matrix SplitUnitary Sp Filter Topology
open scoped Matrix Matrix.Norms.Operator
noncomputable section
variable {F D P : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    [NontriviallyNormedField P] [CharZero P] [CompleteSpace P] (v : Place B P)

def Conjugates (f : B.PlaneFrame d) (a : GroupSp (Fin 3) P) : Prop :=
  ∀ g, a * g * a⁻¹ ∈ v.subgroup f ↔ g ∈ (specialLevi (Fin 3) P).range

variable [TopologicalSpace D]
def continuousAtPlace : Prop := Continuous (v.δ ∘ B.toLocal v.σ)

omit [CompleteSpace P] in
theorem vector_continuous (ct : v.continuousAtPlace) :
    letI := matrixNorm v.δ
    Continuous v.vectorAt := by
  let := matrixNorm v.δ
  have h : IsEmbedding v.δ := (matrixIsometry v.δ).isometry.isEmbedding
  have c : Continuous (B.toLocal v.σ) := h.isInducing.continuous_iff.mpr ct
  exact continuous_pi fun i => c.comp (continuous_apply i)

omit [CompleteSpace P] in
theorem frame_limit (ct : v.continuousAtPlace) :
    letI := matrixNorm v.δ
    Tendsto (fun f : B.PlaneFrame d => (v.vectorAt f.w,v.vectorAt f.z))
      (B.frames d) (𝓝 (v.localBasis 1,v.localBasis 2)) := by
  let := matrixNorm v.δ
  have lim : Tendsto (fun f : B.PlaneFrame d => (f.w,f.z)) (B.frames d)
      (𝓝 (basis D 1,basis D 2)) := tendsto_comap
  have c := v.vector_continuous ct
  rw [← v.vectorAt_basis,← v.vectorAt_basis]
  exact ((c.prodMap c).tendsto _).comp lim

theorem nearby (h₁ : d 1 = 1) (h₂ : d 2 = 1) (ct : v.continuousAtPlace)
    {U : Set (GroupSp (Fin 3) P)} (hu : U ∈ 𝓝 1) :
    ∀ᶠ f : B.PlaneFrame d in B.frames d, ∃ a ∈ U, v.Conjugates f a := by
  let := matrixNorm v.δ
  let := matrixAlgebra v.δ
  have := matrixComplete v.δ
  have := matrixStar v.δ v.adj
  let H := B.planeAt d v.σ
  let b := v.localBasis
  let κ := diagonalEmbedding v.δ
  have base (x : P) : κ (algebraMap P (P × P) x) = algebraMap P (B.Local v.σ) x :=
    diagonalEmbedding_scalar v.δ x
  have cont : Continuous (fun z : (Fin 3 → B.Local v.σ) × (Fin 3 → B.Local v.σ) =>
      H.h z.1 z.2) := by
    simp only [H,hermitian,Fin.sum_univ_three]
    fun_prop
  have orth (i j : Fin 3) (ne : i ≠ j) : H.h (b i) (b j) = 0 := by
    rw [show b i = _ from (v.vectorAt_basis i).symm,show b j = _ from (v.vectorAt_basis j).symm]
    exact v.local_orthogonal (B.orthogonal d ne)
  let action := fun g : GroupSp (Fin 3) P =>
    ((v.iso d g).val : (Fin 3 → B.Local v.σ) → Fin 3 → B.Local v.σ)
  have emb : IsEmbedding action := standard_embedding v.δ v.adj
    (B.localModel v.σ) (localDiagonal d v.σ)
  rw [emb.isInducing.nhds_eq_comap,mem_comap] at hu
  obtain ⟨W,hW,sub⟩ := hu
  have one : action 1 = id := by unfold action; rw [map_one]; rfl
  rw [one] at hW
  have near := Form.local_conjugacy cont (B.localModel v.σ) κ base
    (v.local_unit h₁) (v.local_unit h₂) (orth 0 1 (by decide)) (orth 0 2 (by decide))
    (orth 1 2 (by decide)) hW
  filter_upwards [(v.frame_limit (d := d) ct).eventually near] with f hf
  have e := v.local_orthogonal f.ew
  have z := v.local_orthogonal f.ze
  have u := v.local_orthogonal f.zw
  rw [v.vectorAt_basis] at e z
  obtain ⟨T,small,_,test⟩ := hf e (by rw [H.symm,z,star_zero]) (by rw [H.symm,u,star_zero])
  obtain ⟨a,rfl⟩ := (v.iso d).surjective T
  refine ⟨a,sub small,fun g => ?_⟩
  rw [subgroup_iff,standard_iff v d g,map_mul,map_inv,map_mul]
  exact test _

end
end ACSP.Hermitian.QuaternionModel.Place
