import ACSP.IsotropicImage

/-! # Equivariant representatives for the isogeny kernel

Average arbitrary lifts over the unit group. Its order p-1 is -1 on
p-torsion, so the normalizing factor is simply negation.
-/
namespace ACSP.Arithmetic.Dihedral
open Sp
open scoped Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime] {I M : Type} [DecidableEq I]
    [AddCommGroup M] [Module (ZMod p) M]
    {b : M →ₗ[ZMod p] Vec I (ZMod p)} {i : I}

def scalePair (i : I) (a : (ZMod p)ˣ) (z : Vec I (ZMod p)) : Vec I (ZMod p) :=
  fun j => if j = .inl i then a.val * z j else if j = .inr i then a.inv * z j else z j

theorem Aligned.scale [Fintype I] (h : Aligned b i) (a : (ZMod p)ˣ)
    (z : restSpace b i × ZMod p) :
    scalePair i a (part b i z) = part b i (oneCoordinate a _ z) := by
  ext j
  by_cases l : j = .inl i
  · rw [l,scalePair,ite_eq_left rfl,part_coord,part_coord]
    rfl
  by_cases r : j = .inr i
  · rw [r,scalePair,ite_eq_right (by simp),ite_eq_left rfl,h.opposite (h.mem z),
      mul_zero,h.opposite (h.mem _)]
  rw [scalePair,ite_eq_right l,ite_eq_right r]
  simp only [part,Pi.add_apply,Pi.smul_apply,Sp.basis,Pi.single_eq_of_ne l,smul_zero]
  rfl

theorem oneCoordinate_mul (a c : (ZMod p)ˣ) {J : Type} (z : J × ZMod p) :
    oneCoordinate (a*c) J z = oneCoordinate a J (oneCoordinate c J z) :=
  Prod.ext rfl (mul_assoc a.val c.val z.2)

theorem oneCoordinate_inv (a : (ZMod p)ˣ) {J : Type} (z : J × ZMod p) :
    oneCoordinate a⁻¹ J (oneCoordinate a J z) = z := by
  rw [← oneCoordinate_mul,inv_mul_cancel]
  exact Prod.ext rfl (one_mul _)

omit [DecidableEq I] in
theorem unit_sum (x : Vec I (ZMod p)) : -(∑ _a : (ZMod p)ˣ, x) = x := by
  rw [Finset.sum_const,Finset.card_univ,ZMod.card_units,← Nat.cast_smul_eq_nsmul (ZMod p),
    Nat.cast_sub (Fact.out : p.Prime).one_lt.le,CharP.cast_eq_zero,Nat.cast_one,
    zero_sub,neg_smul,one_smul,neg_neg]

variable (α : (ZMod p)ˣ →* M ≃ₗ[ZMod p] M)

def average {J : Type} (v : J × ZMod p → M) (z : J × ZMod p) : M :=
  -(∑ a : (ZMod p)ˣ, α a⁻¹ (v (oneCoordinate a J z)))

theorem average_act {J : Type} (v : J × ZMod p → M) (c : (ZMod p)ˣ)
    (z : J × ZMod p) : α c (average α v z) = average α v (oneCoordinate c J z) := by
  simp only [average,map_neg,map_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulRight c) (fun a => α c (α a⁻¹ (v (oneCoordinate a J z))))]
  apply Finset.sum_congr rfl
  intro a _
  simp only [show (Equiv.mulRight c) a = a*c from rfl,oneCoordinate_mul,← LinearEquiv.mul_apply,← map_mul,
    mul_inv_rev,mul_inv_cancel_left]

theorem Aligned.representatives [Fintype I] (h : Aligned b i)
    (act_b : ∀ a m, b (α a m) = scalePair i a (b m)) :
    ∃ rep : restSpace b i × ZMod p → M, (∀ z, b (rep z) = part b i z) ∧
      ∀ a z, α a (rep z) = rep (oneCoordinate a _ z) := by
  choose v hv using fun z => LinearMap.mem_range.mp (h.mem z)
  refine ⟨average α v,?_,average_act α v⟩
  intro z
  simp only [average,map_neg,map_sum,act_b,hv,h.scale,oneCoordinate_inv]
  exact unit_sum _

end
end ACSP.Arithmetic.Dihedral
