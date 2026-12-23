import ACSP.DihedralSplitTorsion
import Mathlib.LinearAlgebra.Matrix.RowCol

/-! # A module of order p squared over the full matrix ring is the column module -/
namespace ACSP.Hermitian.Orders
open Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E]
local notation "vec" => (Fin 2 → ZMod p)
local notation "Mat" => Matrix (Fin 2) (Fin 2) (ZMod p)

theorem column_module (ρ : Mat →+* AddMonoid.End E) (card : Nat.card E = p^2) :
    ∃ e : vec ≃+ E, ∀ A x, e (A *ᵥ x) = ρ A (e x) := by
  have gt : 1 < Nat.card E := by
    rw [card]
    exact one_lt_pow₀ (Fact.out : p.Prime).one_lt (by decide)
  have : Finite E := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card E)).2
  let : Fintype E := Fintype.ofFinite E
  have : Nontrivial E := Fintype.one_lt_card_iff_nontrivial.mp (by rwa [← Nat.card_eq_fintype_card])
  obtain ⟨x,hx⟩ := exists_ne (0 : E)
  have : Nontrivial (AddMonoid.End E) := ⟨1,0,fun h => hx (DFunLike.congr_fun h x)⟩
  let u : vec := Pi.single 0 1
  have ne : ρ (replicateCol (Fin 2) u) ≠ 0 := by
    rw [← map_zero ρ,Ne,ρ.injective.eq_iff,replicateCol_eq_zero]
    exact fun h => (one_ne_zero (α := ZMod p)) (by simpa [u] using congrFun h 0)
  obtain ⟨y,hy⟩ : ∃ y, ρ (replicateCol (Fin 2) u) y ≠ 0 :=
    by_contra fun h => ne (AddMonoidHom.ext fun x => not_not.mp (not_exists.mp h x))
  let f : vec →+ E :=
    { toFun := fun x => ρ (replicateCol (Fin 2) x) y
      map_zero' := by simp
      map_add' := by intro x z; rw [replicateCol_add,map_add]; rfl }
  have act (A : Mat) (x : vec) : f (A *ᵥ x) = ρ A (f x) := by
    change ρ (replicateCol (Fin 2) (A *ᵥ x)) y = _
    rw [replicateCol_mulVec,map_mul]
    rfl
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    funext j
    by_contra h
    change x j ≠ 0 at h
    have eq := act (Matrix.single 0 j (x j)⁻¹) x
    rw [single_mulVec_eq,inv_mul_cancel₀ h,one_smul,hx,map_zero] at eq
    exact hy eq
  have bij := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod,card]⟩
  exact ⟨AddEquiv.ofBijective f bij,act⟩
end
end ACSP.Hermitian.Orders
