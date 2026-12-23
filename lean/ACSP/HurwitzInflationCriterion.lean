import ACSP.HurwitzCommutingLifts

/-! # Inflation tested on one signed element and the generators of one factor

In the source it suffices to lift the sign on the two outside
pairs and the generators on the first pair. Each generator lift
must commute with the lifted sign. No relations among the lifts
of the generators need to hold.
-/
namespace ACSP.Hurwitz.FiniteModel.Blocks
open Matrix Sp
noncomputable section
variable {F k : Type} [Field F] [Field k]
local notation "L" => SpecialLinearGroup (Fin 2) F
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F
local notation "M₆" => Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F
local notation "Triple" => L × L × L
open ProductCohomology Inflation
open scoped Matrix

variable [Fintype F] {G X : Type} [Group G] [Group X] (C : CentralQuotient F G)
    (p : X →* G) (ζ : X)

def LiftsFirst (a : L) : Prop := ∃ x, Commute ζ x ∧ p x = C.π (axis 0 a)

theorem lift_all (shear : ∀ t, LiftsFirst C p ζ (n t))
    (fourier : LiftsFirst C p ζ (w F)) (a : L) :
    ∃ u, toBlocks C p ζ u = (a,1,1) := by
  let U : Submonoid L := (toBlocks C p ζ).range.toSubmonoid.comap (left : L →* Triple)
  have member (s : L) (h : LiftsFirst C p ζ s) : s ∈ U := by
    obtain ⟨x,c,e⟩ := h
    have m : inclusion (s,1,1) = axis 0 s := DFunLike.congr_fun left_eq s
    exact ⟨⟨(x,s,1,1),c,e.trans (congrArg C.π m.symm)⟩,rfl⟩
  have le : Submonoid.closure (insert (w F) (Set.range n)) ≤ U := by
    apply Submonoid.closure_le.mpr
    rintro _ (rfl | ⟨t,rfl⟩)
    · exact member _ fourier
    exact member _ (shear t)
  rw [generate C.two] at le
  exact le (Submonoid.mem_top a)

theorem inflation_criterion [CharP k 2] (D : Formulas F k) (count : OrderFormula F)
    (hz : p ζ = C.π (inclusion (firstSign * lastSign)))
    (shear : ∀ t, LiftsFirst C p ζ (n t))
    (fourier : LiftsFirst C p ζ (w F)) :
    InjectiveTwo (simpleAction C D) p :=
  inflation_lifts D (toBlocks C p ζ) (doubleSign C p ζ hz) rfl
    (central_lift C p ζ hz) (lift_all C p ζ shear fourier) C count p
    (toSource C p ζ) (fun u => u.property.2)

end
end ACSP.Hurwitz.FiniteModel.Blocks
