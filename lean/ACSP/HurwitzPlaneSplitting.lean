import ACSP.HurwitzPlaneDetection

/-!
# Splitting on the three planes from a splitting on the lattice

Conjugacy gives equality of the values at zero on the two sign
changes. The value on their product therefore vanishes. The central
lift on the outer plane now detects the coefficient of the evaluation
cocycle in the symmetrized primitive.
-/
namespace ACSP.Hurwitz.Inflation
open ProductCohomology Module
noncomputable section

variable {G L P F k : Type} [Group G] [Group L] [Group P] [Field F] [Field k]

variable (ρ : G →* Functions F k ≃ₗ[k] Functions F k) (ι : L →* G)

structure Swap (z₁ z₂ : L) where
  a : G
  σ : L →* L
  conjugate : ∀ x, a * ι (σ x) = ι x * a
  exchange : σ z₁ = z₂
  origin : ∀ v, ρ a v 0 = v 0
  sign : ∀ v, ρ (ι z₁) v 0 = v 0

structure OuterPlane (z₁ z₂ : L) (P : Type) [Group P] where
  q : P →* L
  z : P
  image : q z = z₁*z₂
  central : ∀ g, z*g = g*z
  plane : Set (Space F)
  detects : DetectsOrigin ((ρ.comp ι).comp q) plane
  negates : ∀ v x, x ∈ plane → ρ (ι (q z)) v x = v (-x)

variable [CharP k 2] {z₁ z₂ : L} (swap : Swap ρ ι z₁ z₂)
    (one : FirstZero (ρ.comp ι))
    {β : G → G → Functions F k} (h : Two ρ β) (mem : ∀ x y, β x y ∈ S F k)

include swap one h mem in
theorem double_sign {d : L → Functions F k}
    (hd : ∀ x y, β (ι x) (ι y) = boundary (ρ.comp ι) d x y) :
    d (z₁*z₂) 0 = 0 := by
  obtain ⟨v,hv⟩ := one _ (conjugate_one ρ ι swap.a swap.σ swap.conjugate h hd)
  have e := congrFun (hv z₁) 0
  simp only [difference,crossing,Pi.sub_apply,swap.origin,swap.exchange,(mem _ _).1,
    diff,MonoidHom.comp_apply,swap.sign,sub_self,sub_zero] at e
  have t := (mem (ι z₁) (ι z₂)).1
  rw [hd,boundary,Pi.sub_apply,Pi.add_apply,MonoidHom.comp_apply,swap.sign,
    sub_eq_zero,← sub_eq_zero.mp e,CharTwo.add_self_eq_zero] at t
  exact t.symm

include swap one h mem in
theorem split_on_planes [Fintype F] (two : (2 : F) ≠ 0)
    (norm : ∀ g v, symmetrize F k (ρ (ι g) v) = ρ (ι g) (symmetrize F k v))
    (origin : ∀ g v, symmetrize F k v = 0 → ρ (ι g) v 0 = v 0)
    (odd : NoAdd L k) (free : NoFixed (ρ.comp ι)) (second : SecondZero (ρ.comp ι))
    (outer : OuterPlane ρ ι z₁ z₂ P)
    (a : P → Functions F k) (ma : ∀ g, a g ∈ S F k)
    (pull : ∀ g t, β (ι (outer.q g)) (ι (outer.q t)) =
      boundary ((ρ.comp ι).comp outer.q) a g t) :
    ∃ c : L → Functions F k, (∀ g, c g ∈ S F k) ∧
      ∀ g t, β (ι g) (ι t) = boundary (ρ.comp ι) c g t := by
  have coc : Two (ρ.comp ι) (fun x y => β (ι x) (ι y)) := by
    intro x y z
    simpa only [map_mul,MonoidHom.comp_apply] using h (ι x) (ι y) (ι z)
  obtain ⟨d,hd⟩ := second _ coc
  have md (g t : L) : boundary (ρ.comp ι) d g t ∈ S F k := (hd g t) ▸ mem (ι g) (ι t)
  obtain ⟨v,ev,hv⟩ := primitive_norm (ρ.comp ι) norm free one d md
  have dz : d (outer.q outer.z) 0 = 0 := by
    rw [outer.image]
    exact double_sign ρ ι swap one h mem hd
  have vz := detect_coefficient (ρ.comp ι) outer.q outer.z outer.central outer.plane
    outer.detects outer.negates d dz v hv a ma (by intro g t; rw [← hd,pull])
  obtain ⟨c,mc,hc⟩ := adjust_primitive (ρ.comp ι) norm two odd origin d md v ev vz hv
  exact ⟨c,mc,fun g t => (hd g t).trans (hc g t)⟩

end
end ACSP.Hurwitz.Inflation
