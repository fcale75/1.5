import ACSP.CechLeftExact

/-!
# Dimension shifting on the finite cover

Lift a primitive modulo the initial sheaf to a cocycle in the middle
sheaf. Subtracting this lift gives a primitive in the initial sheaf.
In degree one the lift uses global sections, in higher degrees it uses
only sections on the intersections.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (D : Atlas X s o) (S : ShortComplex X.Modules)

variable [Mono S.f]

theorem terms_complete (ex : S.Exact) {n : ℕ} {c : group p S.X₁ D (n+1)}
    {b z : group p S.X₂ D n} (hb : d p S.X₂ D n b = onTerms p D S.f (n+1) c)
    (hz : d p S.X₂ D n z = 0) (eq : onTerms p D S.g n z = onTerms p D S.g n b) :
    ∃ a, d p S.X₁ D n a = c := by
  obtain ⟨a,ha⟩ := terms_kernel p D S ex (b-z) (by rw [map_sub,eq,sub_self])
  refine ⟨a,terms_inj p D S _ ?_⟩
  rw [← map_d,ha,map_sub,hz,sub_zero,hb]

def globalCochain (M : X.Modules) (x : Sections p M ⊤) : group p M D 0 :=
  fun _ => restrict p M le_top x

variable [CharP k 2]

theorem global_closed (M : X.Modules) (x : Sections p M ⊤) :
    d p M D 0 (globalCochain p D M x) = 0 := by
  funext J
  rw [d_apply]
  let y := restrict p M (show region D J.val ≤ ⊤ from le_top) x
  trans ∑ _ ∈ J.val, y
  · apply Finset.sum_congr rfl
    intro j hj
    have h : J.val.erase j ⊆ D.I ∧ (J.val.erase j).card = 0+1 :=
      ⟨(Finset.erase_subset _ _).trans J.property.1,by
        rw [Finset.card_erase_of_mem hj,J.property.2]⟩
    rw [readAt,dite_eq_left h]
    exact restrict_trans p M le_top (region_anti D (Finset.erase_subset _ _)) x
  rw [Finset.sum_const,J.property.2]
  change (2:ℕ) • y = 0
  rw [two_smul]
  exact Cover.twice (k := k) y

variable [TopCat.Presheaf.IsFlasque S.X₂.presheaf]

theorem shift_zero (ex : S.Exact) (onto : Function.Surjective (S.g.app ⊤)) :
    exactAt p S.X₁ D 0 := by
  intro c hc
  obtain ⟨b,hb,closed⟩ := terms_primitive p D S hc
  obtain ⟨x,hx⟩ := glue p S.X₃ D _ closed
  obtain ⟨y,rfl⟩ := onto x
  refine terms_complete p D S ex hb (global_closed p D S.X₂ y) ?_
  exact funext fun J => (onSections_restrict p S.g le_top y).trans (hx J)

theorem shift_succ (ex : S.Exact) (n : ℕ)
    (onto : ∀ J : indices D n, Function.Surjective (S.g.app (region D J.val)))
    (next : exactAt p S.X₃ D n) : exactAt p S.X₁ D (n+1) := by
  intro c hc
  obtain ⟨b,hb,closed⟩ := terms_primitive p D S hc
  obtain ⟨a,ha⟩ := next _ closed
  obtain ⟨y,rfl⟩ := terms_onto p D S n onto a
  refine terms_complete p D S ex hb (square p S.X₂ D n y) ?_
  rwa [← map_d]

end
end ACSP.Inversion.ProjectivePair.Cech
