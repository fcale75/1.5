import ACSP.DihedralLatticeAction

/-! # The y-coordinate supplies the integral rank-one group -/
namespace ACSP.Hermitian.Orders
open Module Submodule
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D]

open Form.UnitPair.Frame NumberField IsDedekindDomain
variable {r : ℕ}
namespace AuxiliaryOrder
variable (A : AuxiliaryOrder D r)
open Matrix
open scoped Matrix.Module
variable {V : Type} [AddCommGroup V] [Module Dᵐᵒᵖ V]
    {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ} (F : P.Frame m)
local notation "J" => Fin 3 ⊕ Fin m
local notation "ι" => inclusion A.S

open ACSP.Arithmetic.Dihedral.RankOne
variable [Fact A.p.Prime]
open ACSP.Arithmetic.Dihedral
variable [CharZero D]
    {G X : Type} [Group G] [TopologicalSpace G] [Ring X]
    [TopologicalSpace X] [IsTopologicalRing X] [T2Space X]
local notation "blk" => Matrix (Fin 3 ⊕ Fin m) (Fin 3 ⊕ Fin m) (Matrix (Fin 2) (Fin 2) ℤ_[A.p])
local notation "Δ" => F.levelTwo (inclusion A.S)
namespace LatticeAction
variable {A F} {S : IntegralSplit A} {q : Levels.Hat (F.levelTwo (inclusion A.S)) →* G}
    (C : LatticeAction A F S q X)
open Form.UnitPair
local notation "y₀" => (Sum.inl (1 : Fin 3) : Fin 3 ⊕ Fin m)

def fullAtPrime : Prop :=
  ∀ g : blk, (∀ i j, ∑ l, (g l i).adjugate * g (swap m l) j =
    if swap m i = j then 1 else 0) → ((1 : X),g) ∈ Set.range C.mat

omit [IsTopologicalRing X] [T2Space X] [CharZero D] in
theorem block_mem (fullAt : C.fullAtPrime) (g : Group₂ ℤ_[A.p]) :
    ((1 : X),block y₀ g) ∈ Set.range C.mat := by
  apply fullAt
  intro i j
  rw [Finset.sum_eq_single i]
  · rw [block,Matrix.diagonal_apply_eq,Matrix.diagonal_apply]
    by_cases hj : swap m i = j
    · rw [ite_eq_left hj,ite_eq_left hj]
      have h : swap m i = y₀ ↔ i = y₀ := by
        have fixed : swap m y₀ = y₀ := by simp [Form.UnitPair.swap,Equiv.swap_apply_def]
        exact ⟨fun t => (swap m).injective (t.trans fixed.symm),fun t => t.symm ▸ fixed⟩
      by_cases he : i = y₀
      · rw [ite_eq_left he,ite_eq_left (h.mpr he),adjugate_mul,g.property,one_smul]
      simp [he,h]
    simp [hj]
  · intro l _ hl
    rw [block,Matrix.diagonal_apply_ne _ hl]
    simp
  simp

variable {M : Type} [AddCommGroup M]
    {e : ((Fin 3 ⊕ Fin m) → Fin 2 → ZMod A.p) ≃+ M}
    {π : G →* Equiv.Perm M}

omit [IsTopologicalRing X] [T2Space X] in
theorem level (L : LocalBlocks C.mat π e y₀) (g : Δ) :
    g ∈ A.common F ↔ ∀ x ∈ kernel S.betaMatrix e,
      π (q (Levels.inclusion (Δ) g)) x ∈ kernel S.betaMatrix e := by
  rw [S.test]
  constructor
  · intro h x hx
    obtain ⟨w,rfl⟩ := e.surjective x
    intro j
    rw [L.reduction,C.rational]
    apply h w _ j
    intro a
    have u := hx a
    simpa only [AddEquiv.symm_apply_apply] using u
  · intro h w hw j
    have z : e w ∈ kernel S.betaMatrix e := by
      intro a
      rw [AddEquiv.symm_apply_apply]
      exact hw a
    have u := h _ z j
    rw [L.reduction,C.rational] at u
    exact u

end LatticeAction
end AuxiliaryOrder
end
end ACSP.Hermitian.Orders
