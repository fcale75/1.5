import ACSP.CechSheafMap

/-! # Descent of cohomology vanishing through an odd isogeny

For the direct image of the pulled back bundle, use descent only in
degree zero on opens. Summing the translates of a primitive upstairs
produces a primitive downstairs.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
noncomputable section

variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    {M P : X.Modules} (D : Atlas X s o)
    {G : Type} [Group G] [Fintype G]

/-- The map on sections identifies the original sheaf with the invariants
of the direct image. The action is written on the left. -/
structure InvariantSections (M P : X.Modules) (G : Type) [Group G] where
  pull : M ⟶ P
  act : G → (P ⟶ P)
  comp : ∀ g h, act h ≫ act g = act (g*h)
  fixed : ∀ g, pull ≫ act g = pull
  inj : ∀ U, Function.Injective (onSections p pull U)
  descend : ∀ U (x : Sections p P U), (∀ g, onSections p (act g) U x = x) →
    ∃ y, onSections p pull U y = x

namespace InvariantSections
variable {p} (A : InvariantSections p M P G)

omit [Fintype G] in
theorem injective (n : ℕ) : Function.Injective (onTerms p D A.pull n) := by
  intro x y e
  exact funext fun J => A.inj _ (congrFun e J)

theorem sum_lift (n : ℕ) (c : group p P D n) :
    ∃ b, onTerms p D A.pull n b = ∑ g, onTerms p D (A.act g) n c := by
  let u := ∑ g, onTerms p D (A.act g) n c
  have fixed (g : G) : onTerms p D (A.act g) n u = u := by
    unfold u
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h => ?_)
    rw [show (Equiv.mulLeft g) h = g*h from rfl,← A.comp]
    rfl
  have lift (J : indices D n) := A.descend (region D J.val) (u J)
    (fun g => congrFun (fixed g) J)
  choose b hb using lift
  exact ⟨b,funext hb⟩

theorem odd_sum [CharP k 2] (odd : Odd (Fintype.card G))
    (n : ℕ) (c : group p M D n) :
    ∑ g, onTerms p D (A.act g) n (onTerms p D A.pull n c) = onTerms p D A.pull n c := by
  have h (g : G) : onTerms p D (A.act g) n (onTerms p D A.pull n c) =
      onTerms p D A.pull n c := by
    change onTerms p D (A.pull ≫ A.act g) n c = _
    rw [A.fixed]
  simp only [h,Finset.sum_const,Finset.card_univ]
  obtain ⟨m,hm⟩ := odd
  rw [hm,add_smul,one_smul,mul_comm,mul_smul,two_smul,Cover.twice (k := k),smul_zero,zero_add]

theorem exact_downstairs [CharP k 2] (odd : Odd (Fintype.card G))
    (n : ℕ) (c : group p M D (n+1))
    (e : ∃ b, d p P D n b = onTerms p D A.pull (n+1) c) :
    ∃ b, d p M D n b = c := by
  obtain ⟨b,hb⟩ := e
  obtain ⟨x,hx⟩ := A.sum_lift D n b
  refine ⟨x,A.injective D (n+1) ?_⟩
  rw [← map_d,hx,map_sum]
  simp only [map_d,hb]
  exact A.odd_sum D odd _ c

include A in
theorem index_downstairs [CharP k 2] (odd : Odd (Fintype.card G))
    (up : indexOne p P D) : indexOne p M D := by
  let _ := up.1
  refine ⟨⟨fun x y => A.inj ⊤ (Subsingleton.elim _ _)⟩,?_⟩
  intro n c hc
  apply A.exact_downstairs D odd (n+1)
  apply up.2 n
  rw [map_d,hc,map_zero]

end InvariantSections
end
end ACSP.Inversion.ProjectivePair.Cech
