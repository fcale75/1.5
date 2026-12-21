import ACSP.AlbertAxes
import ACSP.DoubleBasis
import ACSP.LocalPair

/-! # Any two elements of the rational octonions lie in a quaternion subalgebra -/
namespace ACSP.Cayley.Composition
open Module
noncomputable section
variable {F O : Type} [Field F] [CharZero F] [NonAssocRing O] [Module F O] [StarRing O]
    [IsScalarTower F O O] [SMulCommClass F O O] [Nontrivial O] [FiniteDimensional F O]
    {M : Composition F O} (dim : finrank F O = 8) (ani : ∀ x : O, x ≠ 0 → M.norm x ≠ 0)

include dim ani in
theorem containing_pair (x y : O) :
    ∃ P : M.Pair, P.a ≠ 0 ∧ P.b ≠ 0 ∧
      x ∈ LinearMap.range P.map ∧ y ∈ LinearMap.range P.map := by
  obtain ⟨i,ni,pi,hx⟩ : ∃ i : O, i ≠ 0 ∧ star i = -i ∧ (M.pure x = i ∨ M.pure x = 0) := by
    by_cases e : M.pure x = 0
    · obtain ⟨i,n,p,_⟩ := M.perpendicular dim 0 0 0
      exact ⟨i,n,p,.inr e⟩
    exact ⟨_,e,M.pure_star x,.inl rfl⟩
  let v := M.pure y
  let c := (M.norm i + M.norm v - M.norm (i+v)) / (2 * M.norm i)
  have ort := M.orthogonal pi (M.pure_star y) (c := c) (by
    rw [mul_comm 2,mul_assoc]
    exact (div_mul_cancel₀ _ (mul_ne_zero two_ne_zero (ani i ni))).symm)
  obtain ⟨j,nj,pj,ji,hy⟩ : ∃ j : O, j ≠ 0 ∧ star j = -j ∧ j*i = -(i*j) ∧
      (v + c • i = j ∨ v + c • i = 0) := by
    by_cases e : v + c • i = 0
    · obtain ⟨j,n,p,h,_⟩ := M.perpendicular dim i 0 0
      exact ⟨j,n,p,h pi,.inr e⟩
    exact ⟨_,e,ort.1,ort.2,.inl rfl⟩
  let P : M.Pair := ⟨i,j,pi,pj,ji⟩
  let S := LinearMap.range P.map
  have mi : i ∈ S := P.i_mem
  have mx : M.pure x ∈ S := hx.elim (fun e => e.symm ▸ mi) (fun e => e.symm ▸ S.zero_mem)
  have mj : v + c • i ∈ S :=
    hy.elim (fun e => e.symm ▸ (show j ∈ S from P.j_mem)) (fun e => e.symm ▸ S.zero_mem)
  have my : M.pure y ∈ S := by
    simpa only [add_sub_cancel_right] using S.sub_mem mj (S.smul_mem c mi)
  refine ⟨P,neg_ne_zero.mpr (ani i ni),neg_ne_zero.mpr (ani j nj),?_,?_⟩
  · simpa only [pure,sub_add_cancel] using S.add_mem mx (P.scalar_mem (M.re x))
  simpa only [pure,sub_add_cancel] using S.add_mem my (P.scalar_mem (M.re y))

include dim ani in
theorem containing_column (x : Fin 3 → O) (i : Fin 3) (real : x i = M.re (x i) • (1:O)) :
    ∃ (D : Type) (_ : Ring D) (_ : StarRing D) (_ : Algebra F D)
      (_ : Hermitian.QuaternionModel F D) (C : Double.Coordinates F D O) (z : Fin 3 → D),
      ∀ j, C.incl (z j) = x j := by
  obtain ⟨j,k,all⟩ : ∃ j k : Fin 3, ∀ l, l = i ∨ l = j ∨ l = k := by
    fin_cases i
    · exact ⟨1,2,by decide⟩
    · exact ⟨0,2,by decide⟩
    · exact ⟨0,1,by decide⟩
  obtain ⟨P,a,b,u,v⟩ := containing_pair dim ani (x j) (x k)
  obtain ⟨C,eq,_⟩ := P.doubling dim (trace_regular ani) a b
  have mem (l : Fin 3) : x l ∈ LinearMap.range C.incl := by
    rw [eq]
    rcases all l with rfl|rfl|rfl
    · exact real.symm ▸ P.scalar_mem (M.re (x l))
    · exact u
    exact v
  choose z hz using mem
  exact ⟨_,_,_,_,P.model,C,z,hz⟩

end
end ACSP.Cayley.Composition
