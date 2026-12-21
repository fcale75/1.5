import ACSP.HilbertFrobeniusSemisimplification

/-! # Transporting the spaces whose codimensions enter the conductor -/
namespace ACSP.LocalInertia
open Matrix
noncomputable section
variable {k : Type} [Field k] (e : k ≃+* ℂ) (c : GL (Fin 2) ℂ)

def columnChange : (Fin 2 → k) ≃+ (Fin 2 → ℂ) where
  toFun x := (c⁻¹).val *ᵥ (e ∘ x)
  invFun y := e.symm ∘ (c.val *ᵥ y)
  left_inv x := by
    dsimp only
    rw [mulVec_mulVec,Units.mul_inv,one_mulVec]
    exact funext fun _ => e.symm_apply_apply _
  right_inv y := by
    dsimp only
    rw [← Function.comp_assoc,show e ∘ e.symm = id from funext e.apply_symm_apply,Function.id_comp,mulVec_mulVec,
      Units.inv_mul,one_mulVec]
  map_add' x y := by
    rw [show e ∘ (x + y) = (e ∘ x) + (e ∘ y) from funext fun i => map_add e (x i) (y i),
      mulVec_add]

theorem columnChange.smul (a : k) (x : Fin 2 → k) :
    columnChange e c (a • x) = e a • columnChange e c x := by
  change (c⁻¹).val *ᵥ (e ∘ (a • x)) = _
  rw [show e ∘ (a • x) = e a • (e ∘ x) from funext fun i => map_mul e a (x i), mulVec_smul]
  rfl

theorem columnChange.action (x : Fin 2 → k) (A : Matrix (Fin 2) (Fin 2) k)
    (B : Matrix (Fin 2) (Fin 2) ℂ) (h : e.toRingHom.mapMatrix A = transportWD c B) :
    columnChange e c (A *ᵥ x) = B *ᵥ columnChange e c x := by
  have m : e ∘ (A *ᵥ x) = e.toRingHom.mapMatrix A *ᵥ (e ∘ x) :=
    funext (e.toRingHom.map_mulVec A x)
  change (c⁻¹).val *ᵥ (e ∘ (A *ᵥ x)) = B *ᵥ (c⁻¹).val *ᵥ (e ∘ x)
  rw [m,h,mulVec_mulVec,mulVec_mulVec]
  change ((c⁻¹).val * (c.val * B * (c⁻¹).val)) *ᵥ _ = _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]

theorem columnChange.dim (U : Submodule k (Fin 2 → k)) (V : Submodule ℂ (Fin 2 → ℂ))
    (h : ∀ x, x ∈ U ↔ columnChange e c x ∈ V) :
    Module.finrank k U = Module.finrank ℂ V := by
  let E := columnChange e c
  let j : U ≃+ V := {
    toFun x := ⟨E x.val,(h _).mp x.property⟩
    invFun y := ⟨E.symm y.val,(h _).mpr (by change E _ ∈ V; rw [E.apply_symm_apply]; exact y.property)⟩
    left_inv x := Subtype.ext (E.symm_apply_apply _)
    right_inv y := Subtype.ext (E.apply_symm_apply _)
    map_add' x y := Subtype.ext (map_add E _ _) }
  exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv e j e.bijective
    (fun a x => Subtype.ext (columnChange.smul e c a x.val)))

end
end ACSP.LocalInertia
