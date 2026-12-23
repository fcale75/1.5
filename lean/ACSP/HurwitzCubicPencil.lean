import ACSP.HurwitzCubicKernel

/-! # Two ternary cubics for the reduction of the Hurwitz group at two

The first cubic is the Hermitian form. The second is the product of
the three coordinates in an orthonormal basis. The two generators
act on their span by triangular matrices. -/
namespace ACSP.Hurwitz.Arithmetic.ResiduePencil
open Words Matrix
noncomputable section
variable {K : Type} [Field K] [CharP K 2] (z : K) (root : z^2+z+1 = 0)
local notation "Vec" => Fin 3 → K
set_option maxHeartbeats 2000000

def herm (v : Fin 3 → K) := v 0 ^ 2 * v 2 + v 0 * v 2 ^ 2 + v 1 ^ 3
def tri (v : Fin 3 → K) := v 1 * (v 0 ^ 2 + v 0 * v 2 + v 2 ^ 2)

def reduction : Projective →* Matrix (Fin 3) (Fin 3) K :=
  QuotientGroup.lift signs (matrixAtTwo z root) (by
    intro g h
    apply MonoidHom.mem_ker.mpr
    change (residueOrder z root).mapMatrix (integralPart g) = 1
    rcases h with h|h
    · have e : integralPart g = 1 := by
        apply integral_unique
        rw [forget_integralPart,h,map_one]
      rw [e,map_one]
    have e : integralPart g = -1 := by
      apply integral_unique
      rw [forget_integralPart,h,map_neg,map_one]
    rw [e,map_neg,map_one]
    apply Matrix.ext
    intro i j
    rw [Matrix.neg_apply,CharTwo.neg_eq])

def matrix : H →* Matrix (Fin 3) (Fin 3) K := (reduction z root).comp wordMap

theorem on_generators (g : Gen) :
    matrix z root (PresentedGroup.of g) =
      if g then !![0,0,1; 0,z^2,1; 1,z^2,z^2] else !![0,0,z^2; 0,z,0; z^2,0,0] := by
  have e : z^2 = 1 + z := by
    have h : z^2 = -(1+z) := by linear_combination root
    rw [h,CharTwo.neg_eq]
  rw [matrix,MonoidHom.comp_apply,word_generator]
  change matrixAtTwo z root (generatorLift g) = _
  ext i j
  rw [at_two_entry,generator_digits]
  cases g <;> fin_cases i <;> fin_cases j <;>
    simp [entryDigits,residueValue,e,CharTwo.neg_eq,CharTwo.add_self_eq_zero]

theorem change (g : Gen) (v : Fin 3 → K) :
    herm (matrix z root (PresentedGroup.of g) *ᵥ v) = herm v ∧
    tri (matrix z root (PresentedGroup.of g) *ᵥ v) =
      z^2 * tri v + (if g then (1 : K) else 0) * herm v := by
  rw [on_generators]
  have two := CharTwo.two_eq_zero (R := K)
  cases g <;> simp [herm,tri,mulVec,dotProduct,Fin.sum_univ_succ] <;> grind


def point (K : Type) [Field K] : Fin 3 → K := ![0,1,0]
def value (h : H) : K := tri (matrix z root h *ᵥ point K)

theorem first_column (g : Gen) :
    value z root (PresentedGroup.of g) = if g then 1 else 0 := by
  rw [value,(change z root g _).2]
  simp [herm,tri,point]

def weight : H →* K := character (z^2) (squared_root z root)

theorem law (g : H) (v : Fin 3 → K) :
    herm (matrix z root g *ᵥ v) = herm v ∧
    tri (matrix z root g *ᵥ v) = weight z root g * tri v + value z root g * herm v := by
  let m := matrix z root
  let w := weight z root
  let P (x : H) := ∃ t : K, ∀ u : Fin 3 → K,
    herm (m x *ᵥ u) = herm u ∧ tri (m x *ᵥ u) = w x * tri u + t * herm u
  have all (x : H) : P x := by
    obtain ⟨a,rfl⟩ := PresentedGroup.mk_surjective rels x
    induction a using FreeGroup.induction_on with
    | one =>
      rw [map_one]
      exact ⟨0,fun u => by simp⟩
    | of i =>
      have e : w (PresentedGroup.of i) = z^2 := by
        change (z^2)^(cubic (PresentedGroup.of i)).toAdd.val = _
        rw [cubic_generator,show unit.toAdd.val = 1 from rfl,pow_one]
      refine ⟨if i then 1 else 0,fun u => ?_⟩
      change herm (m (PresentedGroup.of i) *ᵥ u) = _ ∧
        tri (m (PresentedGroup.of i) *ᵥ u) = w (PresentedGroup.of i) * _ + _
      rw [e]
      exact change z root i u
    | inv_of i ih =>
      obtain ⟨t,h⟩ := ih
      rw [map_inv]
      let b : H := PresentedGroup.of i
      refine ⟨-(w b⁻¹ * t),fun u => ?_⟩
      have hx : herm (m b *ᵥ (m b⁻¹ *ᵥ u)) = herm (m b⁻¹ *ᵥ u) ∧
          tri (m b *ᵥ (m b⁻¹ *ᵥ u)) = w b * tri (m b⁻¹ *ᵥ u) + t * herm (m b⁻¹ *ᵥ u) :=
        h _
      rw [mulVec_mulVec,← map_mul,mul_inv_cancel,map_one,one_mulVec] at hx
      have hw : w b⁻¹ * w b = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
      refine ⟨hx.1.symm,?_⟩
      change tri (m b⁻¹ *ᵥ u) = w b⁻¹ * tri u + _ * herm u
      rw [hx.2,← hx.1,mul_add,← mul_assoc,hw]
      ring
    | mul a b ha hb =>
      rw [map_mul]
      obtain ⟨s,hs⟩ := ha
      obtain ⟨t,ht⟩ := hb
      refine ⟨w (PresentedGroup.mk rels a) * t + s,fun u => ?_⟩
      rw [map_mul,map_mul,← mulVec_mulVec,(hs _).1,(hs _).2,(ht _).1,(ht _).2]
      exact ⟨rfl,by ring⟩
  obtain ⟨t,ht⟩ := all g
  have e : value z root g = t := by
    change tri (m g *ᵥ point K) = _
    rw [(ht _).2]
    simp [tri,herm,point]
  rw [e]
  exact ht v

theorem cocycle (g h : H) :
    value z root (g*h) = weight z root g * value z root h + value z root g := by
  unfold value
  rw [map_mul,← mulVec_mulVec,(law _ _ g _).2,(law _ _ h _).1]
  simp [herm,point,value]

end
end ACSP.Hurwitz.Arithmetic.ResiduePencil
