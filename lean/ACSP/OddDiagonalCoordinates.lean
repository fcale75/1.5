import ACSP.OddDiagonalGroup

/-! # From a pair exchanged in the finite flat model to a unit -/
namespace ACSP.TwoLines
open Matrix
open scoped Matrix Classical
noncomputable section
variable {W G Y k R Ω : Type} [Group W] [Group G] [Group Y] [Field k]
    [CommRing R] [Field Ω] [Algebra R Ω]
    {τ : W →* (Ω ≃ₐ[R] Ω)} {ρ : G →* GL (Fin 2) k} {ε : Quadratic G} {j : W →* G} {w : W}

variable [CharP k 2] [TopologicalSpace G] {B : GL (Fin 2) k}

open IntegralPoints
variable {A S : Type} [CommRing A] [Algebra R A] [Module.Finite R A]
    [CommRing S] [Algebra R S] [IsDomain S] [IsDiscreteValuationRing S]


/-- All coordinates over a finite extension can be measured in a single DVR. -/
def IntegerRings [TopologicalSpace W] (τ : W →* (Ω ≃ₐ[R] Ω)) : Prop :=
  ∀ H : Subgroup W, IsOpen (H : Set W) →
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : IsDomain S)
      (_ : IsDiscreteValuationRing S) (ι : S →ₐ[R] Ω), Function.Injective ι ∧
      (∀ y, IsIntegral R (ι y)) ∧
      ∀ z, IsIntegral R z → (∀ g ∈ H, τ g z = z) → ∃ y, ι y = z

omit [TopologicalSpace G] in
theorem Coordinates.unit (C : Coordinates A τ ρ j) (sq : ρ (j w * j w) = 1)
    (nz : ρ (j w) ≠ 1) (ι : S →ₐ[R] Ω) (inj : Function.Injective ι)
    (int : ∀ y, IsIntegral R (ι y))
    (inS : ∀ z, IsIntegral R z → (∀ g ∈ (ρ.comp j).ker, τ g z = z) → ∃ y, ι y = z) :
    Nonempty (SwappingUnit τ (ρ.comp j) w) := by
  have inv (x : C.H) (a : A) (g : W) (hg : (ρ.comp j) g = 1) :
      τ g (C.P x a) = C.P x a := by
    change ρ (j g) = 1 at hg
    exact C.equiv g x x (by rw [hg,Units.val_one,one_mulVec]) a
  obtain ⟨Q,qinj,eq,law⟩ := descend (H := (ρ.comp j).ker) (τ := τ)
    inj C.Δ C.P C.sep C.law inS inv
  obtain ⟨z,hz,mov⟩ := moved C.span nz
  let x : C.H := ⟨z,hz⟩
  let y : C.H := ⟨_,C.stable w z hz⟩
  have ne : x ≠ y := fun e => mov (congrArg Subtype.val e.symm)
  have two : x+x = 0 := Subtype.ext (funext fun i => CharTwo.add_self_eq_zero (z i))
  have xy : (ρ (j w)).val *ᵥ x.val = y.val := rfl
  have yx : (ρ (j w)).val *ᵥ y.val = x.val := by
    rw [← xy,mulVec_mulVec,← Units.val_mul,← map_mul,sq,Units.val_one,one_mulVec]
  have sum : (ρ (j w)).val *ᵥ (x+y).val = (x+y).val := by
    change (ρ (j w)).val *ᵥ (x.val + y.val) = x.val + y.val
    rw [mulVec_add,xy,yx,add_comm]
  obtain ⟨a,b,hn,u,hu⟩ := differences C.Δ (Q 0) (Q (x+y)) (Q x) (Q y) (qinj.ne ne)
    (fun a => by rw [law,add_zero]) (fun a => by rw [law,← add_assoc,two,zero_add])
    (fun a => by rw [law,two]) (law x y)
  have e := congrArg ι hu
  rw [map_mul,map_sub,map_sub,eq,eq,eq,eq] at e
  have nn : C.P 0 a - C.P (x+y) a ≠ 0 := by
    rw [← eq,← eq,← map_sub]
    exact (map_ne_zero_iff _ inj).mpr hn
  refine ⟨⟨ι u.val,(map_ne_zero_iff _ inj).mpr u.ne_zero,int _,?_,?_,?_⟩⟩
  · have iv : (ι u.val)⁻¹ = ι u.inv := inv_eq_of_mul_eq_one_right (by
      rw [← map_mul,u.val_inv,map_one])
    rw [iv]
    exact int _
  · intro g hg
    have z' := congrArg (τ g) e
    rw [map_mul,map_sub,map_sub,inv _ _ g hg,inv _ _ g hg,inv _ _ g hg,inv _ _ g hg] at z'
    exact mul_left_cancel₀ nn (z'.trans e.symm)
  · have z' := congrArg (τ w) e
    rw [map_mul,map_sub,map_sub,C.equiv w 0 0 (mulVec_zero _),C.equiv w _ _ sum,
      C.equiv w _ _ xy,C.equiv w _ _ yx,← neg_sub (C.P x b) (C.P y b),← e,← mul_neg] at z'
    exact mul_left_cancel₀ nn z'

end
end ACSP.TwoLines
