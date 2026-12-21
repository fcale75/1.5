import ACSP.RootAtPlace

/-!
# At odd places where the radicand is a unit

Inertia acts trivially on the residue of the square root.
Interchanging its two signs is therefore impossible. If the
Frobenius fixes the root too, the full decomposition group does.
-/
namespace ACSP.TwoLines
noncomputable section
variable {F Ω W P : Type} [Field F] [Field Ω] [Algebra F Ω] [Group W] [Field P]
    {a : Fˣ} {ε : Quadratic Gal(Ω/F)} {j : W →* Gal(Ω/F)}
    {I : Subgroup Gal(Ω/F)} {φ : Gal(Ω/F)}

structure OddFrobenius (j : W →* Gal(Ω/F)) (I : Subgroup Gal(Ω/F))
    (φ : Gal(Ω/F)) (a : Fˣ) where
  lift : φ ∈ j.range
  generate : j.range ≤ (Subgroup.closure (insert φ (I : Set Gal(Ω/F)))).topologicalClosure
  O : Subring Ω
  val : ∀ x : Ω, x ∈ O ∨ x⁻¹ ∈ O
  R : Type
  [field : Field R]
  odd : (2:R) ≠ 0
  red : O →+* R
  unit : ∃ u : O, u.val = algebraMap F Ω a.val ∧ red u ≠ 0
  inertia : ∀ g ∈ I, ∀ x y : O, g x.val = y.val → red x = red y

attribute [instance] OddFrobenius.field

theorem OddFrobenius.unramified (D : OddFrobenius j I φ a)
    (h : RootCharacter ε a) : I ≤ ε.ker := by
  obtain ⟨x,hx,act⟩ := h
  obtain ⟨u,hu,nu⟩ := D.unit
  have sq : x^2 = u.val := hx.trans hu.symm
  have mem : x ∈ D.O := by
    rcases D.val x with e|e
    · exact e
    by_cases z : x = 0
    · exact z ▸ D.O.zero_mem
    have eq : x⁻¹ * u.val = x := by rw [← sq,pow_two,inv_mul_cancel_left₀ z]
    exact eq ▸ D.O.mul_mem e u.property
  let y : D.O := ⟨x,mem⟩
  have nz : D.red y ≠ 0 := by
    intro e
    apply nu
    rw [show u = y^2 from Subtype.ext sq.symm,map_pow,e,zero_pow (by decide : 2 ≠ 0)]
  intro g hg
  apply (act g).mpr
  apply (eq_or_eq_neg_of_sq_eq_sq _ _ (show (g x)^2 = x^2 by
    rw [← map_pow,hx,g.commutes])).resolve_right
  intro neg
  have eq := D.inertia g hg y (-y) neg
  rw [map_neg,eq_neg_iff_add_eq_zero,← two_mul] at eq
  exact mul_ne_zero D.odd nz eq

theorem OddFrobenius.split (D : OddFrobenius j I φ a)
    (h : RootCharacter ε a) (lc : IsLocallyConstant ε) (fix : ε φ = 1) :
    ∀ g, ε (j g) = 1 := by
  have sub : j.range ≤ ε.ker := by
    apply le_trans D.generate
    apply Subgroup.topologicalClosure_minimal _ _ (lc.isClosed_fiber 1)
    apply (Subgroup.closure_le _).mpr
    rintro _ (rfl|hg)
    · exact fix
    exact D.unramified h hg
  exact fun g => sub (show j g ∈ j.range from ⟨g,rfl⟩)

theorem LocalEmbedding.fixes (D : LocalEmbedding j P) (lift : φ ∈ j.range) (a : Fˣ)
    (sq : IsSquare (D.base a.val)) (x : Ω) (hx : x^2 = algebraMap F Ω a.val) :
    φ x = x := by
  obtain ⟨g,rfl⟩ := lift
  obtain ⟨u,hu⟩ := (isSquare_iff_exists_sq _).mp sq
  have e : (D.ι x)^2 = (algebraMap P D.L u)^2 := by
    rw [← map_pow,hx,D.comm,hu,map_pow]
  apply D.ι.injective
  rw [D.equiv]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ e with r|r
  · rw [r,AlgEquiv.commutes]
  rw [r,map_neg,AlgEquiv.commutes]

end
end ACSP.TwoLines
