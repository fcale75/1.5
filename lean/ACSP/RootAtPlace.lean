import ACSP.QuadraticDensity
import ACSP.PrescribedProduct

/-!
# Restricting the quadratic character and reducing a square root

Triviality on a decomposition group is equivalent to a local
square. At an odd place in the prescribed set, reduction gives
the desired nonzero root in the residue field.
-/
namespace ACSP.TwoLines
noncomputable section
variable {F Ω P W : Type} [Field F] [Field Ω] [Algebra F Ω] [Field P] [Group W]
    {j : W →* Gal(Ω/F)} {ε : Quadratic Gal(Ω/F)} {a : Fˣ}

structure LocalEmbedding (j : W →* Gal(Ω/F)) (P : Type) [Field P] where
  L : Type
  [field : Field L]
  [alg : Algebra P L]
  base : F →+* P
  ι : Ω →+* L
  comm : ∀ b : F, ι (algebraMap F Ω b) = algebraMap P L (base b)
  τ : W →* (L ≃ₐ[P] L)
  equiv : ∀ g x, ι (j g x) = τ g (ι x)
  rational : ∀ x, (∀ g, τ g x = x) → x ∈ Set.range (algebraMap P L)

attribute [instance] LocalEmbedding.field LocalEmbedding.alg

theorem RootCharacter.at_place (h : RootCharacter ε a) (D : LocalEmbedding j P) :
    ∃ x : D.L, x^2 = algebraMap P D.L (D.base a.val) ∧
      ∀ g : W, ε (j g) = 1 ↔ D.τ g x = x := by
  obtain ⟨x,sq,act⟩ := h
  refine ⟨D.ι x,by rw [← map_pow,sq,D.comm],?_⟩
  intro g
  rw [act,← D.equiv,D.ι.injective.eq_iff]

theorem RootCharacter.split_iff (h : RootCharacter ε a) (D : LocalEmbedding j P) :
    (∀ g : W, ε (j g) = 1) ↔ IsSquare (D.base a.val) := by
  obtain ⟨x,sq,act⟩ := h.at_place D
  constructor
  · intro split
    obtain ⟨u,rfl⟩ := D.rational x (fun g => (act g).mp (split g))
    rw [← map_pow] at sq
    exact (isSquare_iff_exists_sq _).mpr ⟨u,(algebraMap P D.L).injective sq.symm⟩
  intro localSq g
  obtain ⟨u,hu⟩ := (isSquare_iff_exists_sq _).mp localSq
  rw [hu,map_pow] at sq
  apply (act g).mpr
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ sq with e|e
  · rw [e,AlgEquiv.commutes]
  rw [e,map_neg,AlgEquiv.commutes]

end
end ACSP.TwoLines

namespace ACSP.Balls.OddPlace
open TwoLines
noncomputable section
variable {T k F Ω W : Type} [Group T] [TopologicalSpace T] [Field k] {Δ : Subgroup T}
    [Field F] [Field Ω] [Algebra F Ω] [Group W] {j : W →* Gal(Ω/F)}
    {ε : TwoLines.Quadratic Gal(Ω/F)} {a : Fˣ} {θ : T ≃* T} (v : OddPlace T k Δ)

theorem reduce_square {u : v.O} (sq : IsSquare u.val) (nz : v.red u ≠ 0) :
    ∃ s : v.F, s ≠ 0 ∧ v.red u = s^2 := by
  obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp sq
  have mem : x ∈ v.O := by
    rcases v.val x with h|h
    · exact h
    by_cases z : x = 0
    · exact z ▸ v.O.zero_mem
    have e : x⁻¹ * u.val = x := by rw [hx,pow_two,inv_mul_cancel_left₀ z]
    exact e ▸ v.O.mul_mem h u.property
  let y : v.O := ⟨x,mem⟩
  have eq : v.red u = v.red y ^ 2 := by rw [← map_pow,show u = y^2 from Subtype.ext hx]
  exact ⟨v.red y,fun e => nz (by rw [eq,e,zero_pow (by decide : 2 ≠ 0)]),eq⟩

theorem split_root (f : ℕ) (B : v.MatrixAt θ) (D : LocalEmbedding j v.P)
    (root : RootCharacter ε a) (split : ∀ g, ε (j g) = 1)
    (odd : (2:v.F) ≠ 0)
    (det : D.base a.val = -((2:v.P)^f * B.a.val.val)) :
    ∃ u : v.F, u ≠ 0 ∧ -(((2^f : ℕ):v.F) * v.red B.a.val) = u^2 := by
  let b : v.O := -((2:v.O)^f * B.a.val)
  have e : D.base a.val = b.val := by
    change D.base a.val = v.O.subtype b
    rw [det]
    simp only [b,map_neg,map_mul,map_pow,map_ofNat]
    rfl
  have sq : IsSquare b.val := e ▸ (root.split_iff D).mp split
  have nz : v.red B.a.val ≠ 0 := (B.a.isUnit.map v.red).ne_zero
  have red : v.red b = -(((2^f : ℕ):v.F) * v.red B.a.val) := by
    simp only [b,map_neg,map_mul,map_pow,map_ofNat,Nat.cast_pow,Nat.cast_ofNat]
  rw [← red]
  apply v.reduce_square sq
  rw [red,Nat.cast_pow,Nat.cast_ofNat]
  exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ odd) nz)

end
end ACSP.Balls.OddPlace
