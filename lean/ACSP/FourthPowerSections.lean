import ACSP.CurveLinearSeries
import Mathlib.Topology.Irreducible

/-! # Separating geometric points with products of translates

Write M = L² and L = N². A nonzero section of N gives sections of L
without common zeros. If M fails to distinguish x and y, products of
opposite translates of sections of L show that the projective map
defined by L is invariant under translation by y-x. Pulling back O(1) then
puts y-x in the geometric kernel of the polarization of M.
-/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian NumberField Module
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section

variable {k X B W Y U P : Type} [Field k] [AddCommGroup X] [AddCommGroup B]
    [AddCommGroup W] [Module k W] [AddCommGroup Y] [Module k Y]
    [AddCommGroup U] [Module k U] [AddCommGroup P]

/-- W and Y are the sections of L and M. The two products record
the theorem of the square on fibers. The pullback class takes values
in the Picard group of the whole product via the projection to X.
Only its values on translates of the map given by L are used. -/
structure FourthPower (k W Y P : Type) [Field k] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [AddCommGroup P] (φ : X →+ B) where
  [top : TopologicalSpace X]
  [irr : PreirreducibleSpace X]
  plus : ∀ x : X, Continuous (fun a => x + a)
  minus : ∀ x : X, Continuous (fun a => x - a)
  locus : Set X
  opens : IsOpen locus
  inhabited : locus.Nonempty
  evalL : X → W →ₗ[k] k
  evalM : X → Y →ₗ[k] k
  square : ∀ a : X, ∃ s : W, ∀ x, evalL x s ≠ 0 ↔ x+a ∈ locus ∧ x-a ∈ locus
  product : ∀ (a : X) (s t : W), ∃ u : Y, ∀ x,
    evalM x u = 0 ↔ evalL (x+a) s = 0 ∨ evalL (x-a) t = 0
  pull : (X → Submodule k W) → P
  embed : B →+ P
  inj : Function.Injective embed
  polar : ∀ d, embed (φ d) = (2 : ℕ) •
    (pull (fun x => (evalL (x+d)).ker) - pull (fun x => (evalL x).ker))

namespace FourthPower
variable {φ : X →+ B} (D : FourthPower k W Y P φ)

theorem freeL (x : X) : ∃ s, D.evalL x s ≠ 0 := by
  let _ := D.top
  let _ := D.irr
  obtain ⟨z,hz⟩ := D.inhabited
  have a : ((fun t => x + t) ⁻¹' D.locus).Nonempty :=
    ⟨z-x,show x+(z-x) ∈ D.locus by rw [show x+(z-x)=z by abel]; exact hz⟩
  have b : ((fun t => x - t) ⁻¹' D.locus).Nonempty :=
    ⟨x-z,show x-(x-z) ∈ D.locus by simpa only [sub_sub_cancel] using hz⟩
  obtain ⟨t,ht⟩ := nonempty_preirreducible_inter
    (D.opens.preimage (D.plus x)) (D.opens.preimage (D.minus x)) a b
  obtain ⟨s,h⟩ := D.square t
  exact ⟨s,(h x).mpr ht⟩

theorem freeM (x : X) : D.evalM x ≠ 0 := by
  obtain ⟨s,hs⟩ := D.freeL x
  obtain ⟨u,hu⟩ := D.product 0 s s
  intro h
  simpa [h,hs] using (hu x).mp (by rw [h]; rfl)

theorem translated {x y : X} (h : ∀ u, D.evalM x u = 0 → D.evalM y u = 0)
    (a : X) (s : W) (hs : D.evalL (x+a) s = 0) : D.evalL (y+a) s = 0 := by
  obtain ⟨t,ht⟩ := D.freeL (y-a)
  obtain ⟨u,hu⟩ := D.product a s t
  exact ((hu y).mp (h u ((hu x).mpr (.inl hs)))).resolve_right ht

theorem kernel {x y : X} (h : ∀ u, D.evalM x u = 0 ↔ D.evalM y u = 0) :
    φ (y-x) = 0 := by
  have eq : (fun z => (D.evalL (z+(y-x))).ker) = (fun z => (D.evalL z).ker) := by
    funext z
    ext s
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    have key : D.evalL (x+(z-x)) s = 0 ↔ D.evalL (y+(z-x)) s = 0 :=
      ⟨D.translated (fun u => (h u).mp) _ _,D.translated (fun u => (h u).mpr) _ _⟩
    rw [show x+(z-x)=z by abel,show y+(z-x)=z+(y-x) by abel] at key
    exact key.symm
  apply D.inj
  rw [D.polar,eq,sub_self,smul_zero,map_zero]

theorem embedding (ker : ∀ x, φ x = 0 → x = 0) :
    Function.Injective (fun x => Projectivization.mk k (D.evalM x) (D.freeM x)) := by
  intro x y eq
  obtain ⟨c,h⟩ := (Projectivization.mk_eq_mk_iff' k _ _ _ _).mp eq
  have nc : c ≠ 0 := by
    intro hc
    rw [hc,zero_smul] at h
    exact D.freeM x h.symm
  apply Eq.symm
  apply sub_eq_zero.mp
  apply ker
  apply D.kernel
  intro u
  rw [← h, LinearMap.smul_apply,smul_eq_mul,mul_eq_zero,or_iff_right nc]

variable {F : Type} [Field F] [NumberField F] {v : OddPlace F}

def series (ker : ∀ x, φ x = 0 → x = 0) (a : FieldAt v →+ X)
    (inc : Y →ₗ[k] U) (zero : U →ₗ[k] k) (shift : FieldAt v → U ≃ₗ[k] U)
    (fiber : ∀ t, ∃ c : kˣ, ∀ y, zero (shift t (inc y)) = c.val * D.evalM (a t) y) :
    LinearSeries k Y U a where
  value := D.evalM
  free := D.freeM
  embedding := D.embedding ker
  inc := inc
  zero := zero
  shift := shift
  fiber t _ := fiber t

end FourthPower
end
end ACSP.Arithmetic.HamiltonSplit
