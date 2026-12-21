import ACSP.CechFlasqueStep

/-! # Positive Čech cohomology of a flasque sheaf on the finite cover -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (M : X.Modules)
    (D : Atlas X s o)

def exactAt (n : ℕ) : Prop :=
  ∀ c : group p M D (n+1), d p M D (n+1) c = 0 → ∃ b, d p M D n b = c

theorem flasque_exact [TopCat.Presheaf.IsFlasque M.presheaf] [CharP k 2] (n : ℕ) :
    exactAt p M D n := by
  intro c hc
  have aux (S : Finset X) (le : S ⊆ D.I) :
      ∃ b : group p M D n, ∀ j ∈ S, vanishesAt p M D (c - d p M D n b) j := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert i S _ ih =>
      obtain ⟨hi,sub⟩ := Finset.insert_subset_iff.mp le
      obtain ⟨b,hb⟩ := ih sub
      have cyc : d p M D (n+1) (c - d p M D n b) = 0 := by
        rw [map_sub,hc,square,sub_zero]
      obtain ⟨a,ha⟩ := kill_vertex p M D hi _ cyc hb
      exact ⟨b+a,by rw [map_add,← sub_sub]; exact ha⟩
  obtain ⟨b,hb⟩ := aux D.I (Finset.Subset.refl _)
  refine ⟨b,Eq.symm (sub_eq_zero.mp ?_)⟩
  funext J
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < J.val.card by rw [J.property.2]; omega)
  have h := hb i (J.property.1 hi) J _ le_rfl (region_at D hi)
  change M.presheaf.map (𝟙 (.op (region D J.val))) _ = 0 at h
  rw [M.presheaf.map_id] at h
  exact h

end
end ACSP.Inversion.ProjectivePair.Cech
