import ACSP.OneSplitPlace

/-!
# Moving two lines into the fixed plane

Only the auxiliary split place is prescribed. A commutator with
the point reflection is supported on two lines after the rational
change of basis. Thus it belongs to the fixed plane up to conjugacy.
-/
namespace ACSP
open Sp Module SplitUnitary Topology Matrix Filter Detection Hermitian
open scoped Matrix Matrix.Norms.Operator
noncomputable section

namespace Detection.Factor
variable {L G : Type*} [Group L] [Group G] [TopologicalSpace L] [TopologicalSpace G]
    [IsTopologicalGroup G] (v : Factor L G)

theorem projection_open (ct : Continuous v.incl) : IsOpenMap v.proj := by
  intro S hs
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  let f := fun y => x * (v.incl (v.proj x))⁻¹ * v.incl y
  have c : Continuous f := continuous_const.mul ct
  have e : f (v.proj x) = x := by simp [f]
  refine Filter.mem_of_superset (c.continuousAt (hs.mem_nhds (e.symm ▸ hx : f (v.proj x) ∈ S))) ?_
  intro y hy
  exact ⟨f y,hy,by unfold f; rw [map_mul,map_mul,map_inv,v.left,v.left,mul_inv_cancel,one_mul]⟩

end Detection.Factor

namespace Hermitian.QuaternionModel.Place
variable {F D P J : Type} [Field F] [CharZero F] [DivisionRing D] [StarRing D] [Algebra F D]
    [CharZero D] {B : QuaternionModel F D} [Fintype J] [DecidableEq J]
    {d : Fin 3 ⊕ J → Fˣ} [NontriviallyNormedField P] [CharZero P] [CompleteSpace P]
    (v : Place B P)
    {E G H : Type} [Group E] [Group G] [Group H] [TopologicalSpace G] [IsTopologicalGroup G]
    {p : E →* G} {j : (B.hermitian d).group →* E} {φ : H →* E}
    (w : Factor (GroupSp (Fin 3 ⊕ J) P) G)

set_option maxHeartbeats 550000 in
theorem block_position (positive : ∀ i, i ≠ Sum.inl 0 → d i = 1)
    (hd : B.definite) (norm : B.NormTheorem) (dense : DenseRange v.σ)
    (incl : Continuous w.incl) (proj : Continuous w.proj)
    (atRat : ∀ g, w.proj (p (j g)) = v.splitMap d g)
    (sub : ∀ g, j (B.block d g) ∈ φ.range) :
    CoordinatePosition j p φ w (j (B.pointAt d (.inl 0))) ⊤ := by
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
    (by rw [eq]; exact v.single_topology d ind) (fun _ _ => trivial) ?_ ?_ ?_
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

end Hermitian.QuaternionModel.Place
end
end ACSP
