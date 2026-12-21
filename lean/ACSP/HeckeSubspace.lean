import ACSP.HeckeSpan

/-! # Passing semisimplicity to functions of a larger level -/
namespace ACSP.ClassSet
open DoubleCoset Module Polynomial
noncomputable section

variable {A K : Type} [Group A] [Field K] {Γ U V : Subgroup A} {S : Finset A}

def forgetLevel (Γ U V : Subgroup A) (x : Classes Γ U) : Classes Γ V := mk Γ V x.out

theorem forgetLevel_mk (inc : U ≤ V) (x : A) :
    forgetLevel Γ U V (mk Γ U x) = mk Γ V x := by
  obtain ⟨γ,hγ,u,hu,e⟩ := mk_out_eq_mul Γ U x
  exact (DoubleCoset.eq.mpr ⟨γ,hγ,u,inc hu,e⟩).symm

theorem pull_hecke (inc : U ≤ V) (hu : Representatives U S) (hv : Representatives V S)
    (x : Classes Γ V → K) :
    hecke K Γ U S (x ∘ forgetLevel Γ U V) = hecke K Γ V S x ∘ forgetLevel Γ U V := by
  funext c
  rw [← out_eq' c,hecke_apply hu,Function.comp_apply,forgetLevel_mk inc,hecke_apply hv]
  exact Finset.sum_congr rfl fun d _ => by rw [Function.comp_apply,forgetLevel_mk inc]

theorem pull_poly (inc : U ≤ V) (hu : Representatives U S) (hv : Representatives V S)
    (p : K[X]) (x : Classes Γ V → K) :
    aeval (hecke K Γ U S) p (x ∘ forgetLevel Γ U V) =
      aeval (hecke K Γ V S) p x ∘ forgetLevel Γ U V := by
  induction p using Polynomial.induction_on generalizing x with
  | C a => rw [aeval_C,aeval_C]; rfl
  | add p q hp hq =>
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,hp,hq]
    rfl
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul _ _ X,map_mul _ _ X,aeval_X,aeval_X,End.mul_apply,
      End.mul_apply,pull_hecke inc hu hv,ih]

theorem semisimple_at_larger_level [Finite (Classes Γ U)]
    (inc : U ≤ V) (hu : Representatives U S) (hv : Representatives V S)
    (ss : End.IsSemisimple (hecke K Γ U S)) :
    End.IsSemisimple (hecke K Γ V S) := by
  apply End.isSemisimple_of_squarefree_aeval_eq_zero ss.minpoly_squarefree
  ext f c
  have h := pull_poly inc hu hv (minpoly K (hecke K Γ U S)) f
  have e := congrFun h (mk Γ U c.out)
  rw [minpoly.aeval,Function.comp_apply,forgetLevel_mk inc,out_eq'] at e
  exact e.symm

end
end ACSP.ClassSet

