import ACSP.DualPointTrace

/-! # Odd torsion is unchanged in size by a finite quotient -/
namespace ACSP.Arithmetic.HamiltonSplit
noncomputable section
variable {G X Y : Type} [AddCommGroup G] [AddCommGroup X] [AddCommGroup Y]

/-- A fiber of a surjective homomorphism is a translate of the kernel. -/
def preimageProduct (f : G →+ X) (onto : Function.Surjective f) (S : AddSubgroup X) :
    (S.comap f) ≃ S × f.ker where
  toFun x := (⟨f x.val,x.property⟩,⟨x.val - (onto (f x.val)).choose,by
    rw [AddMonoidHom.mem_ker,map_sub,(onto _).choose_spec,sub_self]⟩)
  invFun y := ⟨y.2.val + (onto y.1.val).choose,by
    rw [AddSubgroup.mem_comap,map_add,(onto _).choose_spec,
      show f y.2.val = 0 from y.2.property,zero_add]
    exact y.1.property⟩
  left_inv x := Subtype.ext (sub_add_cancel _ _)
  right_inv y := by
    apply Prod.ext
    · apply Subtype.ext
      change f (y.2.val + (onto y.1.val).choose) = y.1.val
      rw [map_add,(onto _).choose_spec,show f y.2.val = 0 from y.2.property,zero_add]
    · apply Subtype.ext
      change _ + _ - (onto (f (y.2.val + (onto y.1.val).choose))).choose = y.2.val
      rw [map_add,(onto _).choose_spec,show f y.2.val = 0 from y.2.property,zero_add,
        add_sub_cancel_right]

abbrev killedBy (G : Type) [AddCommGroup G] (n : ℕ) :=
  (n • AddMonoidHom.id G).ker

theorem quotient_card (π : G →+ X) (onto : Function.Surjective π) (fin : Finite π.ker)
    (n : ℕ) (div : Function.Surjective (fun x : G => n • x)) :
    Nat.card (killedBy X n) = Nat.card (killedBy G n) := by
  let f := n • AddMonoidHom.id G
  have e : (killedBy X n).comap π = π.ker.comap f := by
    ext x
    change n • π x = 0 ↔ π (n • x) = 0
    rw [map_nsmul]
  have le := Nat.card_congr (preimageProduct π onto (killedBy X n))
  have ri := Nat.card_congr (preimageProduct f div π.ker)
  rw [e,ri,Nat.card_prod,Nat.card_prod,mul_comm (Nat.card π.ker)] at le
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos le.symm

end
end ACSP.Arithmetic.HamiltonSplit
