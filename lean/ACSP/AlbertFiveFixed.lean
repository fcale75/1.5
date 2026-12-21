import ACSP.AlbertPlanePerfect
import ACSP.OrthogonalComplement

/-! # Reduction to the pointwise stabilizer of five vectors in the corner

Write O = D + D j. The orthogonal complement of F + D j has form
the reduced norm of D, so it represents every nonzero length.
-/
namespace ACSP.Cayley.Double.Corner
open Matrix Entries Module
noncomputable section
variable {F O : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [NonAssocRing O] [Module F O] [StarRing O]
    [IsScalarTower F O O] [SMulCommClass F O O]
    {d : Fˣ} {S : ScalarStar F O}
local notation "J" => space (weights d) S
local notation "G" => automorphisms (weights d) S
local notation "e" => (fun i : Fin 3 => (axisIn i 1 : J))

open Hermitian Hermitian.QuaternionModel Arithmetic
open scoped Quaternion

variable {A : Type} [CommGroup A] {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]



variable (C : Coordinates F D O) (B : QuaternionModel F D) (hd : B.definite)
    [Nontrivial O] (M : Composition F O)
def five : Submodule F (F × O) :=
  LinearMap.ker ((LinearMap.fst F D D).comp (C.pair.toLinearMap.comp (LinearMap.snd F F O)))

omit [NumberField.IsTotallyReal F] in
theorem perpendicular (a : D) (x : F × O) (hx : x ∈ five C) :
    form M (0,C.incl a) x = 0 := by
  change (C.pair x.2).1 = 0 at hx
  change 0 * x.1 + M.re (C.incl a * star x.2) = 0
  rw [zero_mul,zero_add]
  let y := C.incl a * star x.2
  have hy : (C.pair y).1 = 0 := by simp [y,C.mul,C.pair_incl,C.conj,hx]
  have eq : y + star y = 0 := by
    apply C.pair.injective
    rw [map_add,C.conj,map_zero]
    exact Prod.ext (by simp [hy]) (by simp)
  have ht : (2:F) * M.re y = 0 := by
    apply smul_left_injective F (one_ne_zero : (1:O) ≠ 0)
    dsimp only
    rw [← M.trace,eq,zero_smul]
  exact (mul_eq_zero.mp ht).resolve_left two_ne_zero

variable (ξ : F →+* ℝ) (pos : ∀ ν : F →+* ℝ, ∀ x : O, x ≠ 0 → 0 < ν (M.norm x))

omit [NumberField.IsTotallyReal F] in
include ξ pos hd B in
theorem complement_lengths (v : F × O) (nv : form M v v ≠ 0) :
    ∃ w, form M w w = form M v v ∧ ∀ x ∈ five C, form M w x = 0 := by
  have tp (ν : F →+* ℝ) : 0 < ν (form M v v) := by
    rw [form_self,map_add,map_pow]
    by_cases z : v.2 = 0
    · have n : v.1 ≠ 0 := fun h => nv (by rw [show v = 0 from Prod.ext h z,map_zero])
      rw [z,show M.norm 0 = 0 by simpa using M.norm_smul 0 0,map_zero,add_zero]
      exact sq_pos_of_ne_zero ((map_ne_zero ν).mpr n)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pos ν _ z)
  obtain ⟨a,ha⟩ := (QuadraticForms.reduced_norm F).model hd ξ _ nv tp
  exact ⟨(0,C.incl a),by rw [form_self]; simp [norm_incl B C M,ha],perpendicular C M a⟩

variable [FiniteDimensional F O] (dim : finrank F O = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)

include pos hd B dim neg other in
theorem reduce_five (χ : G →* A)
    (stab : ∀ a : G, (∀ x ∈ five C, a.val (block d S x) = block d S x) → χ a = 1)
    (g : G) : χ g = 1 := by
  obtain ⟨b,hb,mv⟩ := axis_kill ξ neg other M pos dim χ g
  let k := b⁻¹ * g
  have fix : k.val (e 2) = e 2 := by
    change b.val.symm (g.val (e 2)) = e 2
    rw [← mv,b.val.symm_apply_apply]
  let P := fun t : Module.End F (F × O) =>
    ∀ a : G, (∀ x, a.val (block d S x) = block d S (t x)) → χ a = 1
  suffices h : P (action M k) by
    simpa [k,hb] using h k (action_eq M k fix)
  refine Orthogonal.fix_subspace (form M) (form_symm M) (form_anisotropic M ξ (pos ξ))
    (five C) (complement_lengths C B hd M ξ pos) P ?_ ?_ _ (action_form M k fix)
  · intro t full a act
    exact stab a (fun x hx => by rw [act,Orthogonal.mem_fixed.mp (full hx)])
  intro t v w nv eq ih a act
  obtain ⟨r,hr,rot⟩ := pair_kill ξ neg other M pos dim χ w v (eq.trans_ne nv) eq.symm
  have h := ih (r*a) (fun x => by
    change r.val (a.val (block d S x)) = _
    rw [act,rot]
    rfl)
  simpa [hr] using h

end
end ACSP.Cayley.Double.Corner
