import ACSP.HurwitzTranslations
import ACSP.HurwitzTwoValues

/-!
# The two values at the origin

The first r bits give the coefficient at the origin. Both generators
act there by the same nontrivial cubic scalar. We only need equality
of the two actions and surjectivity of A − 1 there.
-/
namespace ACSP.Hurwitz.Machine
open Words Presentation BinaryMinor

open Module
noncomputable section

variable {n r : ℕ} {V : Rep.{0} F H} (b : Basis (Fin n) F V) (hr : r ≤ n)

def originMap : V →ₗ[F] (Fin r → F) :=
  LinearMap.pi fun i : Fin r => b.coord ⟨i.val,lt_of_lt_of_le i.isLt hr⟩

theorem origin_bits (x : ℕ) :
    originMap b hr (readBits b x) = bits r x := by
  funext i
  exact read_index b x ⟨i.val,lt_of_lt_of_le i.isLt hr⟩

theorem mask_eq (x y : ℕ) (h : x &&& (2^r-1) = y &&& (2^r-1)) :
    bits r x = bits r y := by
  funext i
  have e := congrArg (fun z : ℕ => z.testBit i.val) h
  simp [i.isLt] at e
  simp [bits,e]

theorem unit_bits (x : ℕ) (i : Fin r) (h : x &&& (2^r-1) = 2^i.val) :
    bits r x = Pi.basisFun F (Fin r) i := by
  have lo : 2^i.val < (2:ℕ)^r := Nat.pow_lt_pow_right (by decide) i.isLt
  rw [mask_eq (r := r) x (2^i.val) (by rw [h,Nat.and_two_pow_sub_one_of_lt_two_pow lo])]
  funext j
  simp [bits,Nat.testBit_two_pow,Pi.basisFun_apply,Pi.single_apply,Fin.ext_iff,eq_comm]

def sameOrigin (m : Data) (n r : ℕ) : Bool :=
  (List.range n).all fun i =>
    forwardColumn m false i &&& (2^r-1) == forwardColumn m true i &&& (2^r-1)

def diagonalOrigin (m : Data) (r : ℕ) : Bool :=
  (List.range r).all fun i =>
    (List.range (2^r)).any fun x =>
      ((act m.logWidth m.a x ^^^ x) &&& (2^r-1)) == 2^i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem origin_checks (p : ℕ) (hp : p = 3 ∨ p = 5) :
    sameOrigin (data p) (count p) (Formula.degree p) = true ∧
      diagonalOrigin (data p) (Formula.degree p) = true := by
  rcases hp with rfl|rfl <;> decide +kernel

theorem same_origin (m : Data) (a : Action V m (readBits b)) (h : sameOrigin m n r = true)
    (x : V) : originMap b hr (V.ρ A x) = originMap b hr (V.ρ B x) := by
  suffices e : (originMap b hr).comp (V.ρ A) = (originMap b hr).comp (V.ρ B) from
    DFunLike.congr_fun e x
  apply b.ext
  intro i
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← read_power b i,← a.a,← a.b,
    origin_bits,origin_bits]
  exact mask_eq _ _ (beq_iff_eq.mp (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)))

theorem onto_basis {X : Type} [AddCommMonoid X] [Module F X]
    (L : X →ₗ[F] (Fin r → F)) (h : ∀ i, ∃ x, L x = Pi.basisFun F (Fin r) i) :
    Function.Surjective L := by
  rw [← LinearMap.range_eq_top]
  apply top_unique
  rw [← (Pi.basisFun F (Fin r)).span_eq]
  exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)

theorem diag_origin (m : Data) (a : Action V m (readBits b)) (h : diagonalOrigin m r = true) :
    ∀ y, ∃ v : V, originMap b hr (V.ρ A v - v) = y := by
  refine onto_basis ((originMap b hr).comp (V.ρ A - LinearMap.id)) ?_
  intro i
  obtain ⟨x,_,hx⟩ := List.any_eq_true.mp (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt))
  refine ⟨readBits b x,?_⟩
  change originMap b hr (V.ρ A (readBits b x) - readBits b x) = _
  have neg : -readBits b x = readBits b x := by
    rw [← neg_one_smul F,CharTwo.neg_eq,one_smul]
  rw [sub_eq_add_neg,neg,← a.a,← a.add,origin_bits]
  exact unit_bits _ _ (beq_iff_eq.mp hx)

theorem lift_origin (p : ℕ) (hp : p = 3 ∨ p = 5) (deg : Formula.degree p = r)
    (a : Action V (data p) (readBits b)) :
    ∀ y, ∃ z : (stack V).ker, originMap b hr (z.val false) = 0 ∧
      originMap b hr (z.val true) = y := by
  let E := originMap b hr
  let left := (E.comp (LinearMap.proj (ι := Gen) false)).domRestrict (stack V).ker
  let right := (E.comp (LinearMap.proj (ι := Gen) true)).domRestrict (stack V).ker
  suffices s : Function.Surjective (right.domRestrict left.ker) by
    intro y
    obtain ⟨z,hz⟩ := s y
    exact ⟨z.val,LinearMap.mem_ker.mp z.property,hz⟩
  refine onto_basis (right.domRestrict left.ker) ?_
  intro i
  obtain ⟨x,hx,he⟩ := translations p hp i.val (by omega)
  rw [deg] at he
  let m := { data p with shift := x }
  have am : Action V m (readBits b) := ⟨a.zero,a.add,a.a,a.ai,a.b,a.bi⟩
  let z : (stack V).ker := ⟨assignment V m (readBits b),LinearMap.mem_ker.mpr
    (closes V m _ am hx)⟩
  have hz : z ∈ left.ker := LinearMap.mem_ker.mpr (map_zero E)
  refine ⟨⟨z,hz⟩,?_⟩
  change originMap b hr (readBits b x) = _
  rw [origin_bits]
  exact unit_bits _ _ he

end
end ACSP.Hurwitz.Machine
