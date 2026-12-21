import ACSP.SphericalMovement

/-!
# Cosets of a principal subgroup of odd depth

Write t = πⁿ, so the depth is 2n+1. Applying the dilation
diag(πt,(πt)⁻¹) to the shear projection produces translates
indexed by x modulo π. On this family 1+πt²X shifts x by X₁₂.
-/
namespace ACSP.Sp.Line
open Matrix
noncomputable section
variable {P : Type} [Field P] {O : Subring P} (π t : Pˣ)

def shearCoset (x : P) : SL P := diag (π*t) * n (π.inv*x)

theorem shearCoset_matrix (x : P) :
    (shearCoset π t x).val = !![π.val*t.val,t.val*x;0,(π.val*t.val)⁻¹] := by
  change (diag (π*t)).val * (n (π.inv*x)).val = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag,n]
  field_simp

/-- The entries are written in the valuation ring to certify
integrality even at the first depth n=0. -/
def correction {R : Type} [CommRing R] (a b x : R) (X : Matrix (Fin 2) (Fin 2) R) :=
  let y := x + X 0 1
  !![1+a*b^2*X 0 0-y*a^2*b^4*X 1 0,
      b^2*(x*X 0 0-y*X 1 1)-y*x*a*b^4*X 1 0;
      a^3*b^4*X 1 0,1+a*b^2*X 1 1+x*a^2*b^4*X 1 0]

theorem shift_integral (hp : π.val ∈ O) (ht : t.val ∈ O)
    (X : Matrix (Fin 2) (Fin 2) O) (x : O) (g : SL P)
    (level : g.val = 1 + (π.val*t.val^2) • X.map O.subtype) :
    (shearCoset π t (x+X 0 1 : O))⁻¹ * (g * shearCoset π t x) ∈ integralMatrices O := by
  let Y := correction (⟨_,hp⟩ : O) ⟨_,ht⟩ x X
  have e : ((shearCoset π t (x+X 0 1 : O))⁻¹ * (g * shearCoset π t x)).val =
      Y.map O.subtype := by
    change (shearCoset π t (x+X 0 1 : O)).val.adjugate *
      (g.val * (shearCoset π t x).val) = _
    rw [shearCoset_matrix,shearCoset_matrix,adjugate_fin_two,level]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Y,correction,Matrix.mul_apply,Fin.sum_univ_two,one_apply] <;>
      field_simp <;> ring
  intro i j
  rw [e]
  exact (Y i j).property

theorem shift_coset (hp : π.val ∈ O) (ht : t.val ∈ O)
    (X : Matrix (Fin 2) (Fin 2) O) (x : O) (g : SL P)
    (level : g.val = 1 + (π.val*t.val^2) • X.map O.subtype) :
    ∃ h ∈ integralMatrices O, g * shearCoset π t x =
      shearCoset π t (x+X 0 1 : O) * h :=
  ⟨_,shift_integral π t hp ht X x g level,(mul_inv_cancel_left _ _).symm⟩

theorem shearCoset_add (x y : P) :
    shearCoset π t (x+y) = shearCoset π t x * n (π.inv*y) := by
  have eq : n (π.inv*(x+y)) = n (π.inv*x) * n (π.inv*y) := by
    apply Subtype.ext
    change (n _).val = (n _).val * (n _).val
    simp [n,mul_add,add_comm]
  rw [shearCoset,eq,← mul_assoc]
  rfl

variable {F k V : Type} [Field F] [Field k] [AddCommGroup V] [Module k V]
    (red : O →+* F) (ker : ∀ x : O, red x = 0 → π.inv*x.val ∈ O)
    {ρ : SL P →* V ≃ₗ[k] V} {v : V} (fixed : ∀ g ∈ integralMatrices O, ρ g v = v)

include ker fixed in
theorem same_residue {x y : O} (e : red x = red y) :
    ρ (shearCoset π t x) v = ρ (shearCoset π t y) v := by
  have m := ker (x-y) (by rw [map_sub,e,sub_self])
  have mem : n (π.inv*(x-y:O).val) ∈ integralMatrices O := by
    intro a b
    fin_cases a <;> fin_cases b <;> first | exact m | exact O.zero_mem | exact O.one_mem
  have eq : x.val = y.val + (x-y:O).val := by
    change x.val = y.val + (x.val-y.val)
    abel
  rw [eq,shearCoset_add,map_mul,LinearEquiv.mul_apply,fixed _ mem]

end
end ACSP.Sp.Line
