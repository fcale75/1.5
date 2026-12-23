import ACSP.HurwitzLargeRank

/-!
# Passing from even functions to the kernel of evaluation

When all Y-valued cocycles are principal, the S-valued ones are
the coboundaries of the vectors y in Y whose image in the quotient
is fixed. If the quotient is trivial this gives all of Y. Otherwise
it gives exactly S.
-/
namespace ACSP.Hurwitz.Subspace
open Words Presentation Large BaseField Module groupCohomology
noncomputable section

variable {k : Type} [Field k] {S Y : Rep.{0} k H}
    (j : S →ₗ[k] Y) (eq : ∀ g x, j (S.ρ g x) = Y.ρ g (j x))
    (inj : Function.Injective j) (e : Y →ₗ[k] k) (ker : e.ker = j.range)

theorem cob_onto {n : ℕ} (b : Basis (Fin n) k Y)
    (free : ∀ y : Y, Y.ρ A y = y → Y.ρ B y = y → y = 0)
    (rank : (matrix Y b).rank = n) : Function.Surjective (cob Y) := by
  let : FiniteDimensional k Y := Module.Finite.of_basis b
  have d := solution_dimension Y
  rw [← matrix_stack Y b,rank,finrank_eq_card_basis b,Fintype.card_fin] at d
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_of_le_of_finrank_eq le_top
  rw [LinearMap.finrank_range_of_inj (cob_injective Y free),finrank_top,
    finrank_eq_card_basis b,Fintype.card_fin]
  omega

include inj eq in
theorem sub_free (free : ∀ y : Y, Y.ρ A y = y → Y.ρ B y = y → y = 0) :
    ∀ x : S, S.ρ A x = x → S.ρ B x = x → x = 0 := by
  intro x a b
  apply inj
  rw [map_zero]
  exact free _ (by rw [← eq,a]) (by rw [← eq,b])

include inj ker in
theorem in_image (z : (stack Y).ker) :
    z ∈ (project j eq).range ↔ ∀ g : Gen, e (z.val g) = 0 := by
  constructor
  · rintro ⟨x,rfl⟩ g
    exact LinearMap.mem_ker.mp (show j (x.val g) ∈ e.ker by rw [ker]; exact ⟨_,rfl⟩)
  intro h
  have hx (g : Gen) : ∃ x, j x = z.val g := by
    rw [← LinearMap.mem_range,← ker,LinearMap.mem_ker]
    exact h g
  choose x he using hx
  have image : j ∘ x = z.val := funext he
  have mem : x ∈ (stack S).ker := by
    rw [LinearMap.mem_ker]
    funext i
    apply inj
    change j (value S x (words.get i)) = j 0
    rw [natural j eq,image,map_zero]
    exact congrFun (LinearMap.mem_ker.mp z.property) i
  exact ⟨⟨x,mem⟩,Subtype.ext image⟩

include inj ker in
theorem trivial_quotient (all : Function.Surjective (cob Y))
    (triv : ∀ g : Gen, ∀ y : Y, e (Y.ρ (PresentedGroup.of g) y) = e y) :
    Function.Surjective (project j eq) := by
  intro z
  obtain ⟨y,rfl⟩ := all z
  apply (in_image j eq inj e ker _).mpr
  intro g
  change e (Y.ρ (PresentedGroup.of g) y - y) = 0
  rw [map_sub,triv,sub_self]

include eq inj ker in
theorem nontrivial_quotient (all : Function.Surjective (cob Y))
    (no : ∀ y : Y, e (Y.ρ A y) = e y → e y = 0) :
    Function.Surjective (cob S) := by
  intro z
  obtain ⟨y,hy⟩ := all (project j eq z)
  have m : cob Y y ∈ (project j eq).range := ⟨z,hy.symm⟩
  have h := (in_image j eq inj e ker _).mp m false
  change e (Y.ρ A y - y) = 0 at h
  rw [map_sub,sub_eq_zero] at h
  obtain ⟨x,rfl⟩ := show y ∈ j.range by rw [← ker,LinearMap.mem_ker]; exact no y h
  exact ⟨x,project_injective j eq inj (by rw [project_cob,hy])⟩

end
end ACSP.Hurwitz.Subspace
