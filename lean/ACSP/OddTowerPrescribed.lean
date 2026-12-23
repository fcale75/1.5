import ACSP.BlockTorus
import ACSP.OddTowerSplitApprox

/-! # Prescribing the place at which the rank is tested

We use this same place for the contracting element. A separate
split place supplies the noncentral reflection. -/
namespace ACSP
open Sp Module SplitUnitary Topology Matrix Filter Detection Hermitian
open scoped Matrix Matrix.Norms.Operator
noncomputable section

namespace Hermitian.QuaternionModel.SplitAtPlace
variable {F D P J : Type} [Field F] [CharZero F] [DivisionRing D] [StarRing D] [Algebra F D]
    [CharZero D] {B : QuaternionModel F D} [Fintype J] [DecidableEq J]
    {d : Fin 3 ⊕ J → Fˣ} [NontriviallyNormedField P] [CharZero P] [CompleteSpace P]
    (v : SplitAtPlace B P)
    {E G H : Type} [Group E] [Group G] [Group H] [TopologicalSpace G] [IsTopologicalGroup G]
    {p : E →* G} {j : (B.hermitian d).group →* E} {φ : H →* E}
    (w : Factor (GroupSp (Fin 3 ⊕ J) P) G)

set_option maxHeartbeats 550000 in
theorem prescribed_position (positive : ∀ i, i ≠ Sum.inl 0 → d i = 1)
    (hd : B.definite) (norm : B.NormTheorem) (dense : DenseRange v.σ)
    (incl : Continuous w.incl) (proj : Continuous w.proj)
    (atRat : ∀ g, w.proj (p (j g)) = v.splitMap d g)
    (sub : ∀ g, j (B.block d g) ∈ φ.range)
    (U : OpenSubgroup G) (away : w.proj.ker ≤ U.toSubgroup) :
    CoordinatePosition j p φ w (j (B.pointAt d (.inl 0))) U := by
  let := matrixNorm v.δ
  let := matrixAlgebra v.δ
  have := matrixComplete v.δ
  have := matrixStar v.δ v.adj
  let _ : TopologicalSpace D := TopologicalSpace.induced v.singleMap inferInstance
  have ind : IsInducing v.singleMap := IsInducing.induced _
  have := topology_ring ind
  have := topology_star ind v.single_star
  have := topology_inv ind
  have := topology_nondiscrete (fun _ => P) ind (v.single_dense dense)
  have emb : IsEmbedding v.singleMap := ⟨ind,v.singleMap.injective⟩
  have := emb.t1Space
  have eq : w.proj.comp (p.comp j) = v.splitMap d := MonoidHom.ext atRat
  have ct : Continuous (fun x : ((Fin 3 ⊕ J) → D) × ((Fin 3 ⊕ J) → D) =>
      (B.hermitian d).h x.1 x.2) := by
    apply continuous_finsetSum
    intro i _
    fun_prop
  let u := Pi.basisFun D (Fin 3 ⊕ J) (.inl 1)
  refine Form.coordinate_position (u := u) ct (B.norm_axis_ne d (.inl 0)) ?_ ?_ ?_
    (v.single_approximation dense) (w.projection_open incl) proj (incl.comp proj)
    (by rw [eq]; exact v.single_topology d ind) away ?_ ?_ ?_
  · unfold u
    rw [pair_axis]
    simp [Pi.basisFun_apply]
  · have h := positive (.inl 1) (by simp)
    unfold u
    rw [pair_axis]
    simp [Pi.basisFun_apply,h]
  · intro x hx nz
    have e := (B.hermitian d).symm (Pi.basisFun D (Fin 3 ⊕ J) (.inl 0)) x
    rw [hx,star_zero,pair_axis] at e
    exact B.norm_perp d _ positive hd norm x ((mul_eq_zero.mp e).resolve_right
      ((d _).isUnit.map (algebraMap F D)).ne_zero) nz
  · intro x hx
    change w.incl (w.proj x) = 1
    rw [MonoidHom.mem_ker.mp hx,map_one]
  · intro x hx
    rw [pointAt,Form.point_apply,Form.flip_perp hx]
  intro g hg
  obtain ⟨a,rfl⟩ := supported_block hg
  exact sub a

omit [CompleteSpace P] [CharZero P] [CharZero F] [IsTopologicalGroup G] [TopologicalSpace G] in
theorem prescribed_torus (onto : Function.Surjective p)
    (z : Pˣ) (lim : Tendsto (fun m : ℕ => z.val^m) atTop (𝓝 0)) (ne : z.val ≠ 1)
    (atRat : ∀ g, w.proj (p (j g)) = v.splitMap d g) :
    let s := j (B.pointAt d (.inl 0))
    ∃ t : E, SplitTorus p w s t ∧
      p t ∈ (v.splitBlock d).range.map w.incl := by
  let s := j (B.pointAt d (.inl 0))
  have eq : w.proj (p s) = v.splitMap d (B.pointAt d (.inl 0)) := atRat _
  let a : Fin 3 ⊕ J → Pˣ := fun i => if i = .inl 1 then z else 1
  obtain ⟨t,ht⟩ := onto (w.incl (levi (gramMatrix a)))
  have comm : Commute (p t) (p s) := by
    rw [ht]
    apply w.commutes
    rw [eq,map_point]
    exact torus_commute _ _
  refine ⟨t,⟨comm,1,gramMatrix a,fun i => (a i).val,by simpa using ht,rfl,?_,.inl 1,?_⟩,
    _,v.torus_block d a (by intro k; simp [a]),ht.symm⟩
  · intro i
    by_cases h : i = .inl 1
    · subst i
      exact Or.inr lim
    exact Or.inl (by simp [a,h])
  simpa [a] using ne

end Hermitian.QuaternionModel.SplitAtPlace
end
end ACSP

