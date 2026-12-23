import ACSP.FaithfulCoordinates

/-! # A faithful generic representation determines the functions on rational points -/
namespace ACSP.Arithmetic.Principal.AffineGroup
open WithConv GenericPoint
noncomputable section
variable {R I : Type} [CommRing R] [HopfAlgebra ℤ R]
set_option maxHeartbeats 2200000

variable {G W T : Type} [Group G] [AddCommGroup W]
    [Fintype T] [DecidableEq T] (ρ : G → W ≃+ W)
    (b : W ≃+ (T → ℚ)) (e : Points R ℚ ≃* G)

theorem action_stable (mul : ∀ g h w, ρ (g*h) w = ρ g (ρ h w)) :
    stable (coordinateAlgebra (actionEntries ρ b ∘ e)) := by
  let A := coordinateAlgebra (actionEntries ρ b ∘ e)
  let v (s : Bool) (i j : T) : A := ⟨fun x => actionEntries ρ b (e x) (s,i,j),
    Algebra.subset_adjoin ⟨(s,i,j),rfl⟩⟩
  have m (g h : G) (i j : T) :
      actionInBasis ρ b (g*h) (Pi.single j 1) i =
      ∑ k, actionInBasis ρ b h (Pi.single j 1) k * actionInBasis ρ b g (Pi.single k 1) i := by
    rw [← rational_expansion]
    simp [actionInBasis,mul]
  apply of_generators A (S := Set.range (fun t x => (actionEntries ρ b ∘ e) x t)) rfl
  rintro _ ⟨⟨s,i,j⟩,rfl⟩
  cases s
  · refine ⟨⟨T,inferInstance,v false i,fun k => v false k j,fun x y => ?_⟩,?_⟩
    · simp only [Function.comp_apply, map_mul, actionEntries,v,Bool.false_eq_true,ite_false]
      rw [m]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    · simpa [v,actionEntries] using (v true i j).property
  · refine ⟨⟨T,inferInstance,fun k => v true k j,v true i,fun x y => ?_⟩,?_⟩
    · simp only [Function.comp_apply,map_mul,actionEntries,v,ite_true,mul_inv_rev]
      exact m _ _ _ _
    · simpa [v,actionEntries] using (v false i j).property

def faithfulModel (R : Type) [CommRing R] [HopfAlgebra ℤ R] (ρ : G → W ≃+ W) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (b : W ≃+ (T → ℚ))
    (e : Points R ℚ ≃* G) (C : FaithfulCoordinates R (Positions T)),
    ∀ x, C.coords ℚ x = actionEntries ρ b (e x)

theorem faithfulModel.identifies {ρ : G → W ≃+ W} (h : faithfulModel R ρ)
    (mul : ∀ g l w, ρ (g*l) w = ρ g (ρ l w)) : identifies R ρ := by
  obtain ⟨T,i,j,b,e,C,eq⟩ := h
  refine ⟨T,i,j,b,e,?_⟩
  have key : C.coords ℚ = actionEntries ρ b ∘ e := funext eq
  have st := action_stable ρ b e mul
  rw [← key] at st ⊢
  exact C.generate st

end
end ACSP.Arithmetic.Principal.AffineGroup
