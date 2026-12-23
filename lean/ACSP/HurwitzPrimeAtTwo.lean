import ACSP.HurwitzResidueParity

/-! # The residue kernel is generated on either side by 1+i -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
variable {K : Type} [Field K] [CharP K 2] (z : K) (root : z^2+z+1 = 0)

def primeTwo : order := ⟨Tuple.val (1,1,0,0), Tuple.integral _⟩

theorem primeTwo_val : primeTwo.val = 1 + i := by decide +kernel

include root

theorem primeTwo_zero : residueOrder z root primeTwo = 0 := by
  change residueValue z (digits (Tuple.val (1,1,0,0))) = 0
  rw [digits_val,residue_parity z root]
  decide

theorem residue_divisibility (x : order) :
    residueOrder z root x = 0 ↔
      (∃ y : order, x = y * primeTwo) ∧ (∃ y : order, x = primeTwo * y) := by
  constructor
  · intro h
    obtain ⟨a,b,c,d,e⟩ : ∃ a b c d : ℤ, Tuple.val (a,b,c,d) = x.val := by
      obtain ⟨⟨a,b,c,d⟩,e⟩ := Tuple.of_order x.property
      exact ⟨a,b,c,d,e⟩
    change residueValue z (digits x.val) = 0 at h
    rw [← e,digits_val,residue_parity z root] at h
    let u : Tuple := ((a+b-c)/2,(b-a-c-d)/2,(-d)/2,d+c)
    let v : Tuple := ((a+b+c+d)/2,(b-a+c)/2,c+d/2,-c)
    constructor
    · refine ⟨⟨u.val,u.integral⟩,Subtype.ext ?_⟩
      change x.val = u.val * Tuple.val (1,1,0,0)
      rw [← e,← Tuple.value_prod]
      apply congrArg Tuple.val
      simp [u,Tuple.prod]
      omega
    · refine ⟨⟨v.val,v.integral⟩,Subtype.ext ?_⟩
      change x.val = Tuple.val (1,1,0,0) * v.val
      rw [← e,← Tuple.value_prod]
      apply congrArg Tuple.val
      simp [v,Tuple.prod]
      omega
  rintro ⟨⟨y,rfl⟩,_⟩
  rw [map_mul,primeTwo_zero z root,mul_zero]

end
end ACSP.Hurwitz.Arithmetic
