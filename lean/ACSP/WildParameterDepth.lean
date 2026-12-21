import ACSP.UpperRamificationBreak
import ACSP.WildSwanTrace

/-! # A positive break is visible in the traces on wild inertia

An upper break can be computed using just the wild action on a finite
Galois quotient. A nontrivial element on the last active group cannot
have trace two both on itself and on its square. -/
namespace ACSP.LocalInertia
open Matrix
attribute [local instance] closureNorm ultra
noncomputable section
variable {K k : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [Field k]
local notation "Ω" => AlgebraicClosure K

def WildUpperBreak (φ : wild K →* GL (Fin 2) k) (d : ℚ) : Prop :=
  ∃ (E : IntermediateField K Ω) (π : Ω) (b : ℕ),
    FiniteDimensional K E ∧ IsGalois K E ∧
    π ∈ E ∧ 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ (∀ x ∈ E, ‖x‖ < 1 → ‖x‖ ≤ ‖π‖) ∧
    (∀ g : wild K, (∀ x ∈ E, g.val x = x) → φ g = 1) ∧ 0 < b ∧
    (∃ g : wild K, g.val ∈ lowerWild E π (b-1) ∧ φ g ≠ 1) ∧
    (∀ g : wild K, g.val ∈ lowerWild E π b → φ g = 1) ∧
    d = (lowerMass E π b : ℚ) / restrictions E (inertia K)

theorem WildUpperBreak.detect [CharZero k] {φ : wild K →* GL (Fin 2) k} {d : ℚ}
    (h : WildUpperBreak φ d) : ∃ w, (φ w).val.trace ≠ 2 := by
  obtain ⟨E,π,b,fd,gal,_,_,_,_,fac,_,⟨g,_,move⟩,_⟩ := h
  by_contra! all
  exact move (wild_identity E φ fac g (all g) (all (g^2)))

theorem UpperBreak.on_wild {τ : Gal(AlgebraicClosure K/K) →* GL (Fin 2) k} {d : ℚ}
    (h : UpperBreak τ d) : WildUpperBreak (τ.comp (wild K).subtype) d := by
  obtain ⟨E,π,b,fd,gal,hπ,hpos,lt,mx,pos,⟨g,hg,ne⟩,stop,eq⟩ := h
  refine ⟨E,π,b,fd,gal,hπ,hpos,lt,mx,?_,pos,⟨⟨g,hg.1⟩,hg,ne⟩,
    fun x hx => stop x.val hx,eq⟩
  intro x fix
  apply stop x.val
  refine ⟨x.property,?_⟩
  intro y hy _
  rw [fix y hy,sub_self,norm_zero]
  positivity

end
end ACSP.LocalInertia
