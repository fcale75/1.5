import ACSP.CurveFullZeros

/-! # Pullback by multiplication is unique up to a scalar

For degree at least two use a section with full pole order and
the constant section. Their pullbacks have coprime norms. In degree
one the pullback of the constant section has p² distinct zeros.
-/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n m p : ℕ}
    {f g : Space k n →ₗ[k] Space k m}

def Along (p : ℕ) (g : Space k n →ₗ[k] Space k m) : Prop :=
  ∀ z P, vanishes (g z) P ↔ vanishes z (p • P)

omit [CharP k 2] in
theorem zero_vanishes (pos : 0 < m) (P : Points k) :
    vanishes (0 : Space k m) P := by
  cases P with
  | zero =>
    rw [vanishes,show poly (0 : Space k m) = 0 from (norm_zero _ _).mpr ⟨rfl,rfl⟩,natDegree_zero]
    exact pos
  | some x y h =>
    change (0 : k[X]).eval x + y * (0 : k[X]).eval x = 0
    simp

variable [IsAlgClosed k] (hg : Along p g)

include hg in
theorem Along.nonzero (odd : Odd p) (pos : 0 < n) (pm : 0 < m) :
    g (one k n) ≠ 0 := by
  intro e
  obtain ⟨y,h⟩ := all_x (0:k)
  obtain ⟨P,eq⟩ := divide_odd odd (Affine.Point.some 0 y h)
  have a := hg (one k n) P
  change p • P = _ at eq
  rw [e,one_vanishes pos,eq] at a
  exact Affine.Point.some_ne_zero h (a.mp (zero_vanishes pm _))

include hg in
theorem Along.coprime (pos : 0 < n) {z : Space k n} (full : (poly z).natDegree = n) :
    IsCoprime (poly (g z)) (poly (g (one k n))) := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k _ _).mpr
  intro x
  obtain ⟨y,h⟩ := all_x x
  let P := Affine.Point.some x y h
  have at_zero : ¬ vanishes z 0 := by
    change ¬ (poly z).natDegree < n
    rw [full]
    exact lt_irrefl _
  by_cases e : p • P = 0
  · left
    suffices ¬ (poly (g z)).IsRoot x by simpa [IsRoot.def] using this
    rw [root_iff _ h,hg,hg,smul_neg]
    change ¬ (vanishes z (p • P) ∨ vanishes z (-(p • P)))
    simp [e,at_zero]
  right
  suffices ¬ (poly (g (one k n))).IsRoot x by simpa [IsRoot.def] using this
  rw [root_iff _ h,hg,hg,smul_neg,one_vanishes pos,one_vanishes pos,neg_eq_zero]
  exact not_or.mpr ⟨e,e⟩

include hg in
theorem Along.unique (odd : Odd p) (pos : 0 < n) (deg : m = n*p^2) (hf : Along p f) :
    ∃ c : kˣ, ∀ z, f z = c.val • g z := by
  have pm : 0 < m := by rw [deg]; exact Nat.mul_pos pos (pow_pos odd.pos _)
  have same (z P) := (hf z P).trans (hg z P).symm
  by_cases large : 2 ≤ n
  · obtain ⟨z,hz⟩ := full_order k large
    have nv : ¬ vanishes (g z) 0 := by
      rw [hg,smul_zero]
      change ¬ (poly z).natDegree < n
      rw [hz]
      exact lt_irrefl _
    have ne : g z ≠ 0 := fun h => nv (by rw [h]; exact zero_vanishes pm _)
    have d : (poly (g z)).natDegree = m :=
      le_antisymm (degree_le _) (le_of_not_gt nv)
    exact compare_full same z _ ne d (hg.coprime pos hz)
  have nz := hg.nonzero odd pos pm
  apply compare_saturated same _ nz
  let i : {P : Points k // p • P = 0} → ↥(zeros (g (one k n))) :=
    fun P => ⟨P.val,(zeros_mem _ _).mpr ⟨nz,(hg _ P.val).mpr
      ((one_vanishes pos _).mpr P.property)⟩⟩
  have h := Nat.card_le_card_of_injective i (fun _ _ eq => Subtype.ext (congrArg (fun x : ↥(zeros (g (one k n))) => x.val) eq))
  rw [torsion_card k odd,Nat.card_eq_fintype_card,Fintype.card_coe] at h
  exact le_trans (le_of_eq (deg.trans (by rw [show n = 1 by omega,one_mul]))) h

include hg in
theorem Along.equivariant (odd : Odd p) (pos : 0 < n) (deg : m = n*p^2)
    {u : Points k} {a : Space k n ≃ₗ[k] Space k n} {b : Space k m ≃ₗ[k] Space k m}
    (ha : Moves (p • u) a) (hb : Moves u b) :
    ∃ c : kˣ, ∀ z, g (a z) = c.val • b (g z) := by
  let F := b.symm.toLinearMap.comp (g.comp a.toLinearMap)
  have hf : Along p F := by
    intro z P
    change vanishes (b.symm (g (a z))) P ↔ _
    rw [hb.back,hg,ha,smul_sub,sub_add_cancel]
  obtain ⟨c,hc⟩ := hg.unique odd pos deg hf
  exact ⟨c,fun z => by simpa [F] using congrArg b (hc z)⟩

end
end ACSP.Inversion.HamiltonCurve.Pole
