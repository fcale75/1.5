import ACSP.Neighbors

/-!
# Retaining a level character after extension by zero

A norm-one element normalizing the level acts on the extension
with exactly the same eigenvalue as on the original function.
-/
namespace ACSP.ClassSet
noncomputable section
variable {T A k : Type} [Group T] [Group A] [Field k] {Γ U : Subgroup A}
    {e : T →* A} {z : T → k} {x : A → k} {u : T} {c : k}

theorem Represents.move {a : A} {t : T} (rep : Represents e Γ U a t)
    (norm : e u ∈ Subgroup.normalizer (U : Set A)) :
    Represents e Γ U (a * e u) (t*u) := by
  obtain ⟨γ,hγ,w,hw,rfl⟩ := rep
  refine ⟨γ,hγ,_,(Subgroup.mem_normalizer_iff''.mp norm w).mp hw,?_⟩
  rw [map_mul]
  group

theorem Extends.character (ex : Extends e Γ U z x)
    (norm : e u ∈ Subgroup.normalizer (U : Set A))
    (eig : ∀ t, z (t*u) = c * z t) : right k (e u) x = c • x := by
  funext a
  change x (a*e u) = c * x a
  by_cases hit : ∃ t, Represents e Γ U a t
  · obtain ⟨t,rep⟩ := hit
    rw [ex.on_class _ _ (rep.move norm),ex.on_class _ _ rep,eig]
  have miss : ¬∃ t, Represents e Γ U (a*e u) t := by
    rintro ⟨t,rep⟩
    have inv : e u⁻¹ ∈ Subgroup.normalizer (U : Set A) := by
      rw [map_inv]
      exact Subgroup.inv_mem _ norm
    exact hit ⟨t*u⁻¹,by simpa using rep.move inv⟩
  rw [ex.off_class _ hit,ex.off_class _ miss,mul_zero]

theorem Extends.kill (ex : Extends e Γ U z x)
    (norm : e u ∈ Subgroup.normalizer (U : Set A))
    (eig : ∀ t, z (t*u) = c * z t) (nc : c ≠ 1)
    {S : Finset A} (away : ∀ d ∈ S, d * e u = e u * d)
    (fix : right k (e u) (neighbors k S x) = neighbors k S x) : neighbors k S x = 0 := by
  have h := commute away x
  rw [ex.character norm eig,map_smul,fix] at h
  have zero : (c-1) • neighbors k S x = 0 := by rw [sub_smul,h,one_smul,sub_self]
  exact (smul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr nc)

end
end ACSP.ClassSet
