import ACSP.HeckeDivision

/-!
# Simultaneously removing the systems with a nonzero residual eigenvalue

A product of operators λ(q) − T(q) leaves the residual vector
unchanged up to a nonzero scalar. Every characteristic-zero coordinate
remaining in the resulting lift has scalar wild inertia. This applies
also to a difference taken only after reduction.
-/
namespace ACSP.Hecke.Systems
open Matrix
noncomputable section
variable {R k K L V Q I W : Type*} [CommRing R] [IsDomain R] [Field k] [Field K]
    [AddCommGroup L] [Module R L] [AddCommGroup V] [Module k V]
    [Group W] [Finite I]
    {σ : R →+* k} {ι : R →+* K} {red : L →ₛₗ[σ] V} {t : Q → V →ₗ[k] V}
    (D : Systems σ ι red t I W)

def ScalarAt (i : I) : Prop :=
  ∀ w, ∃ d : R, (D.inertia i w).val = d • (1 : Matrix (Fin 2) (Fin 2) R)

omit [Finite I] in
theorem scalar_at (i : I) (zero : ∀ q, σ (D.eig i q) = 0) : D.ScalarAt i := by
  intro w
  obtain ⟨q,hq⟩ := D.frobenius i w
  exact Inertia.scalar_of_odd_order σ _ (hq.symm.trans (zero q)) (D.odd i w)

theorem scalar_lift (u : V →ₗ[k] V) (comm : ∀ q z, t q (u z) = u (t q z))
    (v : L) (kill : ∀ q, u (t q (red v)) = 0) :
    ∃ (w : L) (c : k), c ≠ 0 ∧ u (red w) = c • u (red v) ∧
      ∀ i, ¬D.ScalarAt i → D.coord i w = 0 := by
  classical
  have build (S : Finset I) : ∃ (w : L) (c : k), c ≠ 0 ∧ u (red w) = c • u (red v) ∧
      ∀ i ∈ S, ¬D.ScalarAt i → D.coord i w = 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨v,1,one_ne_zero,(one_smul k _).symm,by simp⟩
    | @insert i S _ ih =>
      obtain ⟨w,c,nc,eq,van⟩ := ih
      by_cases sc : D.ScalarAt i
      · refine ⟨w,c,nc,eq,fun j hj ns => van j ?_ ns⟩
        exact (Finset.mem_insert.mp hj).resolve_left (fun e => ns (e.symm ▸ sc))
      obtain ⟨q,hq⟩ := not_forall.mp (mt (D.scalar_at i) sc)
      refine ⟨D.eig i q • w - D.T q w,σ (D.eig i q) * c,mul_ne_zero hq nc,?_,?_⟩
      · rw [map_sub,map_smulₛₗ,D.reduce,map_sub,map_smul,← comm,eq,map_smul,comm,kill,
          smul_zero,sub_zero,mul_smul]
      intro j hj ns
      rw [map_sub,map_smulₛₗ,smul_eq_mul,D.eigen]
      rcases Finset.mem_insert.mp hj with rfl|mem
      · exact sub_self _
      rw [van j mem ns,mul_zero,mul_zero,sub_zero]
  let _ := Fintype.ofFinite I
  obtain ⟨w,c,nc,eq,van⟩ := build Finset.univ
  exact ⟨w,c,nc,eq,fun i => van i (Finset.mem_univ i)⟩

end
end ACSP.Hecke.Systems
