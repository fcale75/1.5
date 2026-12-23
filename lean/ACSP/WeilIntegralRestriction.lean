import ACSP.WeilIsometry

/-! # Restriction of the Weil action to integral locally constant functions -/
namespace ACSP.Sp.Parameter
open Matrix Weil Weil.LatticeTest IsLocalRing
noncomputable section
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
set_option maxHeartbeats 1800000
variable {E : Type} [NormedField E] [IsUltrametricDist E]
local notation "O" => Hecke.integers E
open Schwartz
variable {χ : Multiplicative P →* (Hecke.integers E)ˣ}
    (lc : IsLocallyConstant (fun t : P => χ (.ofAdd t)))
local notation "ι" => residueMap (O) E (I → P)
local notation "ψ" => reduce_lc (algebraMap (O) E) lc
variable {G : Type} [Group G] (p : G →* GroupSp I P)
    (π : G →* Test E I P ≃ₗ[E] Test E I P)

variable [CharZero P] [LocallyCompactSpace P] [TotallyDisconnectedSpace P]

theorem SignedAction.integral (h : SignedAction lc p π)
    (nt : ∃ t, reduce (residue (O)) χ (.ofAdd t) ≠ 1) :
    ∃ σ : G →* LatticeTest (O) (I → P) ≃ₗ[(O)] LatticeTest (O) (I → P),
      IntegralAction lc p σ ∧ ∀ g f, ι (σ g f) = π g (ι f) := by
  choose b hb using h.preserves lc p π nt
  have inj : Function.Injective (ι) := inclusion_injective
  let u (g : G) : LatticeTest (O) (I → P) ≃ₗ[(O)] LatticeTest (O) (I → P) := {
    toFun := b g
    invFun := b g⁻¹
    left_inv := fun f => inj (by rw [hb,hb,← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one]; rfl)
    right_inv := fun f => inj (by rw [hb,hb,← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one]; rfl)
    map_add' := fun x y => inj (by rw [hb,map_add,map_add,map_add,hb,hb])
    map_smul' := fun a x => inj (by
      change ι (b g (a • x)) = ι (a • b g x)
      rw [hb,map_smul (ι),map_smul (ι),hb,← IsScalarTower.algebraMap_smul E a (ι x),
        ← IsScalarTower.algebraMap_smul E a (π g (ι x)),map_smul]) }
  let σ : G →* LatticeTest (O) (I → P) ≃ₗ[(O)] LatticeTest (O) (I → P) := {
    toFun := u
    map_one' := by
      apply LinearEquiv.ext
      intro f
      apply inj
      change ι (b 1 f) = ι f
      rw [hb,map_one]
      rfl
    map_mul' g j := by
      apply LinearEquiv.ext
      intro f
      apply inj
      change ι (b (g*j) f) = ι (b g (b j f))
      rw [hb,hb,hb,map_mul,LinearEquiv.mul_apply] }
  have eq (g : G) (f : LatticeTest (O) (I → P)) : ι (σ g f) = π g (ι f) := hb g f
  refine ⟨σ,⟨h.onto,?_,?_⟩,eq⟩
  · intro g hg f
    rcases h.sign g hg (ι f) with e|e
    · exact Or.inl (inj ((eq g f).trans e))
    · exact Or.inr (inj (by rw [eq,e,map_neg]))
  · intro g v t f
    apply inj
    rw [eq,reduce_integralS,h.covariance,reduce_integralS,eq]

end
end ACSP.Sp.Parameter
