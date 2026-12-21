import ACSP.OddUniformized
import ACSP.ProductBettiComparison

/-! # The analytic double quotient at every compact open level

The rational action on the domain and the finite adelic group determine the
tower and all its right translations, prior to choosing a split prime. -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular LocalLevel CosetInduction Topology Filter LocalInertia Weil Generation ClassSet
noncomputable section
variable {Γ H R D I : Type} [Group Γ] [Group H] [TopologicalSpace H]
    [Group R] [TopologicalSpace R] [TopologicalSpace D] [MulAction Γ D]
    {t : ℕ} [Fact t.Prime]
local notation "G" => GroupAt ℚ_[t] I
attribute [local instance] BettiTower.top AdelicOrbit.top OrbitSpace.top

variable (ι : Γ →* H) (D : Type) [TopologicalSpace D] [MulAction Γ D]

def adelicRelation (K : Subgroup H) : Setoid (H × D) where
  r z w := ∃ (γ : Γ) (u : H), u ∈ K ∧ z.1 = ι γ * w.1 * u ∧ z.2 = γ • w.2
  iseqv := by
    constructor
    · intro z
      exact ⟨1,1,K.one_mem,by simp,by simp⟩
    · rintro z w ⟨γ,u,hu,h,d⟩
      exact ⟨γ⁻¹,u⁻¹,K.inv_mem hu,by rw [h,map_inv]; group,by rw [d,inv_smul_smul]⟩
    · rintro z w y ⟨γ,u,hu,h,d⟩ ⟨δ,v,hv,j,f⟩
      exact ⟨γ*δ,v*u,K.mul_mem hv hu,by rw [h,j,map_mul]; group,by rw [d,f,mul_smul]⟩

variable [IsTopologicalGroup H]

def analyticShift (J K : CompactLevel H) (a : H) (ha : J.permits K a) :
    C(Quotient (adelicRelation ι D J.group), Quotient (adelicRelation ι D K.group)) := by
  let f := fun z : H × D => Quotient.mk (adelicRelation ι D K.group) (z.1 * a,z.2)
  have ok : ∀ z w, (adelicRelation ι D J.group).r z w → f z = f w := by
    rintro z w ⟨γ,u,hu,h,d⟩
    apply Quotient.sound
    refine ⟨γ,a⁻¹*u*a,ha u hu,?_,d⟩
    change z.1 * a = ι γ * (w.1 * a) * (a⁻¹*u*a)
    rw [h]
    group
  exact ⟨Quotient.lift f ok,continuous_quot_lift ok
    (continuous_quotient_mk'.comp ((continuous_fst.mul continuous_const).prodMk continuous_snd))⟩

def analyticTower : BettiTower H where
  points K := Quotient (adelicRelation ι D K.group)
  shift := analyticShift ι D

def analyticUniformization : Uniformizes (analyticTower ι D) ι D where
  bound := ⊤
  chart K _ := ⟨Quotient.mk (adelicRelation ι D K.group),continuous_quotient_mk'⟩
  quotient _ _ := isQuotientMap_quotient_mk'
  fibers _ _ _ _ := Quotient.eq
  equivariant _ _ _ _ _ _ _ _ := rfl

end
end ACSP.Picard.Sim.Ball.DoubleCosets
