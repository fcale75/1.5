import ACSP.OddTowerThreeConstants
import ACSP.DepthLattice

/-! The three constants are invariant under transport of the whole tower. -/
namespace ACSP.Sp.Parameter.Depth
noncomputable section
variable {R S : Type} [Group R] [Group S] (k : Type) [Field k]

def degreeOneChange (e : S ≃* R) : Cohom R k ≃ₗ[k] Cohom S k := by
  let u : (Additive R →+ k) ≃ₗ[k] (Additive S →+ k) :=
    { toFun := fun f => f.comp e.toAdditive.toAddMonoidHom
      invFun := fun f => f.comp e.symm.toAdditive.toAddMonoidHom
      left_inv := by
        intro f
        ext x
        exact congrArg f (e.toAdditive.apply_symm_apply x)
      right_inv := by
        intro f
        ext x
        exact congrArg f (e.toAdditive.symm_apply_apply x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ((cohomHom R k).trans u).trans (cohomHom S k).symm

def inCoordinates (e : S ≃* R) (U : Subgroup R) : U.comap e.toMonoidHom ≃* U where
  toFun x := ⟨e x.val,x.property⟩
  invFun y := ⟨e.symm y.val,by
    change e (e.symm y.val) ∈ U
    rw [e.apply_symm_apply]
    exact y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)
  map_mul' x y := Subtype.ext (map_mul e _ _)

theorem transport_counts (e : S ≃* R) (Γ : ℕ → Subgroup R) {Q : ℕ} {P : Prop}
    (fin : ∀ j, FiniteDimensional k (Cohom (Γ j) k))
    (h : ThreeConstants Q (fun j => Module.finrank k (Cohom (Γ j) k)) P) :
    (∀ j, FiniteDimensional k (Cohom ((Γ j).comap e.toMonoidHom) k)) ∧
    ThreeConstants Q (fun j => Module.finrank k (Cohom ((Γ j).comap e.toMonoidHom) k)) P := by
  let T := fun j => degreeOneChange k (inCoordinates e (Γ j))
  refine ⟨fun j => ?_,?_⟩
  · have := fin j
    exact Module.Finite.equiv (T j)
  · rw [show (fun j => Module.finrank k (Cohom ((Γ j).comap e.toMonoidHom) k)) =
        (fun j => Module.finrank k (Cohom (Γ j) k)) from funext fun j => (T j).finrank_eq.symm]
    exact h

end
end ACSP.Sp.Parameter.Depth
