import ACSP.SymmetricLifts
import ACSP.ThetaOrbit
import Mathlib.FieldTheory.Finite.Basic

/-! # A scalar-independent section of the theta group on odd torsion

For any lift t of x/2 take t times the inverse of its image under
inversion. This works in arbitrary coefficient characteristic. It
commutes with every automorphism respecting inversion and, on a
pullback, gives the canonical action of the kernel.
-/
namespace ACSP.Inversion.ThetaExtension.Symmetry
open Multiplicative
noncomputable section
variable {p : ℕ} [Fact p.Prime] {M k G : Type} [AddCommGroup M] [Module (ZMod p) M]
    [Field k] [Group G] {E : ThetaExtension k G (Multiplicative M)} (S : E.Symmetry)

def halfPoint (p : ℕ) [Fact p.Prime] {M : Type} [AddCommGroup M] [Module (ZMod p) M]
    (x : M) : M := (2 : ZMod p)⁻¹ • x

def sectionAt (p : ℕ) [Fact p.Prime] {M k G : Type} [AddCommGroup M] [Module (ZMod p) M]
    [Field k] [Group G] {E : ThetaExtension k G (Multiplicative M)} (S : E.Symmetry)
    (x : M) : G :=
  let t := (S.onto (ofAdd (halfPoint p x))).choose
  t * (S.s t)⁻¹

theorem section_eq (x : M) (t : G) (e : E.q t = ofAdd (halfPoint p x)) :
    sectionAt p S x = t * (S.s t)⁻¹ := by
  obtain ⟨a,ha⟩ := E.compare ((S.onto _).choose_spec.trans e.symm)
  unfold sectionAt
  dsimp only
  rw [ha,map_mul,S.fix,mul_inv_rev,mul_assoc,← mul_assoc t,
    ← mul_assoc,(E.central a (t * (S.s t)⁻¹)).eq,mul_inv_cancel_right]

theorem section_q (ne : (2 : ZMod p) ≠ 0) (x : M) :
    E.q (sectionAt p S x) = ofAdd x := by
  obtain ⟨t,ht⟩ := S.onto (ofAdd (halfPoint p x))
  rw [S.section_eq x t ht,map_mul,map_inv,S.over,ht,inv_inv,← ofAdd_add,
    ← two_smul (ZMod p),halfPoint,smul_inv_smul₀ ne]

theorem section_zero : sectionAt p S (0 : M) = 1 := by
  rw [S.section_eq 0 1 (by simp [halfPoint]),map_one,inv_one,one_mul]

theorem section_map (g : G →* G) (α : M ≃ₗ[ZMod p] M)
    (over : ∀ t, E.q (g t) = ofAdd (α (E.q t).toAdd))
    (symm : ∀ t, g (S.s t) = S.s (g t)) (x : M) :
    g (sectionAt p S x) = sectionAt p S (α x) := by
  obtain ⟨t,ht⟩ := S.onto (ofAdd (halfPoint p x))
  have e : E.q (g t) = ofAdd (halfPoint p (α x)) := by
    rw [over,ht,halfPoint,halfPoint,toAdd_ofAdd,map_smul]
  rw [S.section_eq x t ht,S.section_eq (α x) (g t) e,map_mul,map_inv,symm]

variable {V : Type} [AddCommGroup V] [Module k V] (ρ : G →* V ≃ₗ[k] V)

theorem section_fixed (L : Submodule (ZMod p) M) (ω : V)
    (pullback : ∀ x ∈ L, ∃ t, E.q t = ofAdd x ∧ ρ t ω = ω)
    (stable : ∀ t, ρ t ω = ω → ρ (S.s t) ω = ω) :
    Theta.Fixed (L : Set M) (fun x => ρ (sectionAt p S x)) ω := by
  intro x hx
  obtain ⟨t,e,h⟩ := pullback (halfPoint p x) (L.smul_mem _ hx)
  have inv : ρ (S.s t)⁻¹ ω = ω := by
    apply (ρ (S.s t)).injective
    rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one,stable t h]
    rfl
  change ρ (sectionAt p S x) ω = ω
  rw [S.section_eq x t e,map_mul,LinearEquiv.mul_apply,inv,h]

theorem section_law (ne : (2 : ZMod p) ≠ 0)
    (sc : ∀ a v, ρ (E.scalar a) v = a.val • v) :
    ∃ a : M → M → kˣ, Theta.Law a (fun x => ρ (sectionAt p S x)) ∧
      ∀ x y, sectionAt p S x * sectionAt p S y =
        E.scalar (a x y) * sectionAt p S (x+y) := by
  have eq (x y : M) :
      E.q (sectionAt p S x * sectionAt p S y) = E.q (sectionAt p S (x+y)) := by
    rw [map_mul,S.section_q ne,S.section_q ne,S.section_q ne,ofAdd_add]
  choose a ha using fun x y => E.compare (eq x y)
  refine ⟨a,⟨?_,?_⟩,ha⟩
  · intro v
    simp only [section_zero,map_one]
    rfl
  · intro x y v
    rw [← LinearEquiv.mul_apply,← map_mul,ha,map_mul,LinearEquiv.mul_apply,sc]

open scoped commutatorElement

theorem section_comm {a : M → M → kˣ}
    (law : ∀ x y, sectionAt p S x * sectionAt p S y =
      E.scalar (a x y) * sectionAt p S (x+y)) (x y : M) :
    ⁅sectionAt p S x,sectionAt p S y⁆ = E.scalar (a x y / a y x) := by
  rw [commutatorElement_def,mul_assoc, mul_assoc,← mul_assoc _ _ (_ * _),
    ← mul_inv_rev,law,law y x,add_comm y x,mul_inv_rev,
    ← mul_assoc,mul_inv_cancel_right,← map_inv,← map_mul,div_eq_mul_inv]

end
end ACSP.Inversion.ThetaExtension.Symmetry
