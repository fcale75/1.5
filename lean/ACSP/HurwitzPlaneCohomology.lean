import ACSP.HurwitzSignedSwap
import ACSP.HurwitzFirstTransfer

/-!
# Cohomology with coefficients in the simple module

The plane data involve only groups, operators, their restrictions
and the odd index. Neither low-degree vanishing nor the splitting
of an extension over a finite subgroup is assumed.
-/
namespace ACSP.Hurwitz.Inflation
open ProductCohomology Module
noncomputable section

variable {G L P F k : Type} [Group G] [Group L] [Group P] [Field F] [Field k]

variable {A B C R D : Type} [Group A] [Group B] [Group C] [Group R] [Group D]
    (ρ : G →* Functions F k ≃ₗ[k] Functions F k)

structure Planes (A B C R D P : Type) [Group A] [Group B] [Group C] [Group R]
    [Group D] [Group P] where
  ι : (A × B × C) →* G
  inj : Function.Injective ι
  first : Plane ((ρ.comp ι).comp left) 0
  second : Plane (((ρ.comp ι).comp right).comp left) 1
  third : Plane (((ρ.comp ι).comp right).comp right) 2
  no : NoAdd (A × B × C) k
  z₁ : A × B × C
  z₂ : A × B × C
  swap : Swap ρ ι z₁ z₂
  outer : OuterPlane ρ ι z₁ z₂ P
  axis : AxisTest ρ ι swap.a swap.σ R D
  U : Subgroup G
  cover : ∀ g : U, ∃ x, g.val = ι x ∨ g.val = swap.a * ι x
  odd : Odd U.index
  norm : ∀ g v, symmetrize F k (ρ g v) = ρ g (symmetrize F k v)
  origin : ∀ g v, symmetrize F k v = 0 → ρ g v 0 = v 0

variable (T : Planes ρ A B C R D P) [CharP k 2]

include T in
theorem stable (g : G) (v : Functions F k) (m : v ∈ S F k) : ρ g v ∈ S F k := by
  have e := (norm_zero v).mpr m.2
  exact ⟨(T.origin _ _ e).trans m.1,(norm_zero _).mp (by rw [T.norm,e,map_zero])⟩

include T in
omit [CharP k 2] in
theorem free : NoFixed ρ := fun v h => T.first.free v (fun _ => h _)

variable [Fintype F] [Finite G]
include T in
theorem first_class (f : G → Functions F k) (h : One ρ f) (m : ∀ g, f g ∈ S F k) :
    ∃ v, symmetrize F k v = 0 ∧ ∀ g, f g = diff ρ g v := by
  obtain ⟨nf,one,_⟩ := three_planes _ T.first T.second T.third
  exact global_primitive ρ T.ι T.swap T.U T.cover T.odd T.norm T.origin nf one f h m

theorem second_class (two : (2 : F) ≠ 0)
    (β : G → G → Functions F k) (h : Two ρ β) (m : ∀ g l, β g l ∈ S F k)
    (a : P → Functions F k) (ma : ∀ x, a x ∈ S F k)
    (pull : ∀ g t, β (T.ι (T.outer.q g)) (T.ι (T.outer.q t)) =
      boundary ((ρ.comp T.ι).comp T.outer.q) a g t) :
    ∃ c : G → Functions F k, (∀ x, c x ∈ S F k) ∧ ∀ x y, β x y = boundary ρ c x y := by
  obtain ⟨nf,one,second⟩ := three_planes _ T.first T.second T.third
  obtain ⟨d,md,hd⟩ := split_on_planes ρ T.ι T.swap one h m two
    (fun g => T.norm (T.ι g)) (fun g => T.origin (T.ι g)) T.no nf second T.outer a ma pull
  obtain ⟨f,mf,hf⟩ := normalizer_split ρ T.ι T.swap.a T.swap.σ T.swap.conjugate T.axis
    T.norm (stable ρ T) nf one h m md hd T.inj T.U T.cover
  exact transfer ρ β T.U f T.odd h (S F k) (stable ρ T) m mf hf

end
end ACSP.Hurwitz.Inflation
