import ACSP.HurwitzCuspMap

/-!
# Collecting generators in two blocks

To move the second block past the first one, check conjugation only
on generators. For a generator of finite order it suffices to check
one direction.
-/
namespace ACSP.Hurwitz.Words
noncomputable section
variable {G D : Type} [Group G] [Group D]
open scoped Classical

def Preserves (S : Set G) (b : G) : Prop :=
  ∀ a ∈ S, b*a*b⁻¹ ∈ Subgroup.closure S

theorem Preserves.all {S : Set G} {b : G} (h : Preserves S b)
    {a : G} (ha : a ∈ Subgroup.closure S) : b*a*b⁻¹ ∈ Subgroup.closure S := by
  let f : G →* G := (MulAut.conj b).toMonoidHom
  have le : Subgroup.closure S ≤ (Subgroup.closure S).comap f :=
    (Subgroup.closure_le _).mpr (fun _ hx => h _ hx)
  exact le ha

theorem Preserves.inverse {S : Set G} {b : G} (h : Preserves S b)
    (hb : ∃ n : ℕ, b ^ (n+1) = 1) : Preserves S b⁻¹ := by
  obtain ⟨n,hn⟩ := hb
  rw [pow_succ,mul_eq_one_iff_eq_inv] at hn
  rw [← hn]
  clear hn
  induction n with
  | zero =>
    intro a ha
    simp only [pow_zero,inv_one,mul_one,one_mul]
    exact Subgroup.subset_closure ha
  | succ n ih =>
    intro a ha
    rw [pow_succ',show b * b ^ n * a * (b * b ^ n)⁻¹ =
      b * (b ^ n * a * (b ^ n)⁻¹) * b⁻¹ by group]
    exact h.all (ih _ ha)

theorem collect_blocks {S T : Set G}
    (h : ∀ b ∈ T, Preserves S b ∧ Preserves S b⁻¹)
    {g : G} (hg : g ∈ Subgroup.closure (S ∪ T)) :
    ∃ a ∈ Subgroup.closure S, ∃ b ∈ Subgroup.closure T, a*b = g := by
  let F := fun y => ∃ a ∈ Subgroup.closure S, ∃ b ∈ Subgroup.closure T, a*b = y
  have step (x y : G) (hy : F y)
      (hx : x ∈ Subgroup.closure S ∨ (x ∈ Subgroup.closure T ∧ Preserves S x)) :
      F (x*y) := by
    obtain ⟨a,ha,b,hb,rfl⟩ := hy
    rcases hx with hs | ⟨ht,hn⟩
    · exact ⟨x*a,Subgroup.mul_mem _ hs ha,b,hb,mul_assoc _ _ _⟩
    · exact ⟨x*a*x⁻¹,hn.all ha,x*b,Subgroup.mul_mem _ ht hb,by group⟩
  refine Subgroup.closure_induction_left (p := fun z _ => F z)
    ⟨1,Subgroup.one_mem _,1,Subgroup.one_mem _,one_mul _⟩ ?_ ?_ hg
  · intro x hx y _ hy
    apply step _ _ hy
    rcases hx with a | b
    · exact .inl (Subgroup.subset_closure a)
    exact .inr ⟨Subgroup.subset_closure b,(h x b).1⟩
  · intro x hx y _ hy
    apply step _ _ hy
    rcases hx with a | b
    · exact .inl (Subgroup.inv_mem _ (Subgroup.subset_closure a))
    exact .inr ⟨Subgroup.inv_mem _ (Subgroup.subset_closure b),(h x b).2⟩

end
end ACSP.Hurwitz.Words
