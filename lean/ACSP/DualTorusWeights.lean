import ACSP.TorusStabilizer

/-! # Coroots as nontrivial adjoint weights of the dual group

The scalar factor contributes the trivial weight. A nonzero matrix
entry at (r,j) forces the weight to be the ratio of those coordinates.
This argument works over the residue field also in characteristic two.
-/
namespace ACSP.Picard.Sim
open Ball LocalInertia Filter Topology
open scoped Classical
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]
local notation "T" => Torus ℚ_[t] I
local notation "W" => weil t
open Matrix
open scoped Matrix

def DualRoot (α : Torus k I →* kˣ) : Prop :=
  α ≠ 1 ∧ ∃ (c : k) (X : I → Matrix (Fin 3) (Fin 3) k),
    (c,X) ≠ 0 ∧ ∀ a : Torus k I,
      (c,fun i => (diagGL (a.2 i)).val * X i * ((diagGL (a.2 i))⁻¹).val) =
        (α a : k) • (c,X)

def ratio (i : I) (r j : Fin 3) : Torus k I →* kˣ where
  toFun a := a.2 i r / a.2 i j
  map_one' := div_one _
  map_mul' _ _ := mul_div_mul_comm _ _ _ _

theorem dualRoot_ratio {α : Torus k I →* kˣ} (root : DualRoot α) :
    ∃ i r j, r ≠ j ∧ α = ratio i r j := by
  obtain ⟨ne,c,X,nz,h⟩ := root
  have entry : ∃ i r j, X i r j ≠ 0 := by
    by_contra! no
    have zero : X = 0 := funext fun i => Matrix.ext fun r j => no i r j
    have nc : c ≠ 0 := fun z => nz (Prod.ext z zero)
    apply ne
    apply MonoidHom.ext
    intro a
    have e : c = (α a : k) * c := congrArg Prod.fst (h a)
    exact Units.ext (mul_right_cancel₀ nc (e.symm.trans (one_mul c).symm))
  obtain ⟨i,r,j,v⟩ := entry
  have e : α = ratio i r j := by
    apply MonoidHom.ext
    intro a
    have p : ((diagGL (a.2 i)).val * X i * ((diagGL (a.2 i))⁻¹).val) r j =
        (α a : k) * X i r j :=
      congrArg (fun z : k × (I → Matrix (Fin 3) (Fin 3) k) => z.2 i r j) (h a)
    rw [← map_inv,diagGL_val,diagGL_val,mul_diagonal,diagonal_mul] at p
    apply Units.ext
    apply mul_right_cancel₀ v
    change (α a : k) * X i r j = ((a.2 i r / a.2 i j : kˣ) : k) * X i r j
    rw [← p,Pi.inv_apply,Units.val_div_eq_div_val,Units.val_inv_eq_inv_val,div_eq_mul_inv]
    ring
  refine ⟨i,r,j,?_,e⟩
  rintro rfl
  apply ne
  rw [e]
  exact MonoidHom.ext fun a => div_self' (a.2 i r)

theorem acyclic_roots {φ : (W) →* Torus k I} (gen : Generic (constituent φ)) :
    ∀ α, DualRoot α → Wild.Acyclic (α.comp φ) := by
  intro α h
  obtain ⟨i,r,j,ne,rfl⟩ := dualRoot_ratio h
  exact gen.2 i r j ne

end
end ACSP.Picard.Sim
