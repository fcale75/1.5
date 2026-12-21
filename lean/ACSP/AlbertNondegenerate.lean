import ACSP.CompositionBasis

/-! # Nondegeneracy of the trace pairing after scalar extension -/
namespace ACSP.Cayley.Composition
open Module
noncomputable section

variable {F V K O : Type} [Field F] [CharZero F] [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    [Field K] [CharZero K] [NonAssocRing O] [Module K O] [StarRing O]
    [IsScalarTower K O O] [SMulCommClass K O O] [Nontrivial O]
    {M : Composition F V} {N : Composition K O} {σ : F →+* K} (e : Extension M N σ)
    (dim : finrank F V = finrank K O) (nd : M.Nondegenerate)



include nd in
theorem dual_right (l : V →ₗ[F] F) : ∃ x, ∀ y, M.re (y*x) = l y := by
  have equi := LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := M.traceForm) (by rw [Module.finrank_linearMap_self])
  have onto := equi.mp ((injective_iff_map_eq_zero _).mpr fun x hx =>
    nd x (fun y => LinearMap.congr_fun hx y))
  have right : Function.Surjective M.traceForm.flip := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_linearMap_self])).mp
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    let b := finBasis F V
    apply b.ext_elem
    intro i
    obtain ⟨x,hx⟩ := onto (b.coord i)
    change b.coord i y = b.coord i 0
    rw [map_zero,← hx]
    exact LinearMap.congr_fun hy x
  obtain ⟨x,hx⟩ := right l
  exact ⟨x,fun y => LinearMap.congr_fun hx y⟩

include e dim nd in
theorem Extension.nondegenerate : N.Nondegenerate := by
  obtain ⟨b,hb⟩ := e.bases dim nd
  let a := finBasis F V
  intro y hy
  apply b.ext_elem
  intro i
  obtain ⟨x,hx⟩ := dual_right nd (a.coord i)
  have eq : N.traceForm.flip (e.ι x) = b.coord i := by
    apply b.ext
    intro j
    rw [hb]
    change N.re (e.ι (a j) * e.ι x) = b.coord i (e.ι (a j))
    rw [← e.mul,← e.real,hx,show e.ι (a j) = b j from (hb j).symm]
    simp [Basis.coord_apply,Finsupp.single_apply]
  change b.coord i y = b.coord i 0
  rw [map_zero,← eq]
  exact hy _

end
end ACSP.Cayley.Composition
