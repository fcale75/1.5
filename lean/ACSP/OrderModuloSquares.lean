import ACSP.NumberFieldSelmer
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Index

/-! # Counting classes modulo squares in a product -/
namespace ACSP.SquareClasses
noncomputable section

variable {G H : Type} [CommGroup G] [CommGroup H]

def modSquares (G : Type) [CommGroup G] :=
  Nat.card (G ⧸ (powMonoidHom 2 : G →* G).range)

theorem modSquares_congr (e : G ≃* H) : modSquares G = modSquares H := by
  apply Nat.card_congr
  refine (QuotientGroup.congr _ _ e ?_).toEquiv
  apply le_antisymm
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨e x,(map_pow e x 2).symm⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨_,⟨e.symm x,rfl⟩,show e (e.symm x ^ 2) = x ^ 2 by rw [map_pow,e.apply_symm_apply]⟩

theorem modSquares_prod (G H : Type) [CommGroup G] [CommGroup H] :
    modSquares (G × H) = modSquares G * modSquares H := by
  have eq : (powMonoidHom 2 : G × H →* G × H).range =
      (powMonoidHom 2 : G →* G).range.prod (powMonoidHom 2 : H →* H).range := by
    apply le_antisymm
    · rintro _ ⟨⟨x,y⟩,rfl⟩
      exact ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
    rintro ⟨x,y⟩ ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨(a,b),Prod.ext ha hb⟩
  unfold modSquares
  rw [eq,Nat.card_congr (QuotientGroup.prodEquiv _ _),Nat.card_prod]

theorem modSquares_finite (G : Type) [CommGroup G] [Finite G] :
    modSquares G = Nat.card (powMonoidHom 2 : G →* G).ker := by
  let f := (powMonoidHom 2 : G →* G)
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := f.range))
  change Nat.card (G ⧸ f.range) * _ = Nat.card f.ker * _
  rw [← Subgroup.card_eq_card_quotient_mul_card_subgroup f.range,mul_comm,
    ← Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv,
    ← Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker]

theorem modSquares_lattice (I : Type) [Finite I] :
    modSquares (Multiplicative (I → ℤ)) = 2 ^ Nat.card I := by
  let f : Multiplicative (I → ℤ) →* Multiplicative (I → ZMod 2) :=
    { toFun := fun x => Multiplicative.ofAdd (fun i => (x.toAdd i : ZMod 2))
      map_one' := by apply Multiplicative.toAdd.injective; funext i; exact Int.cast_zero
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        funext i
        exact Int.cast_add (x.toAdd i) (y.toAdd i) }
  have onto : Function.Surjective f := by
    intro y
    refine ⟨Multiplicative.ofAdd (fun i => (y.toAdd i).cast),Multiplicative.toAdd.injective ?_⟩
    exact funext fun i => ZMod.intCast_zmod_cast (y.toAdd i)
  have eq : (powMonoidHom 2 : Multiplicative (I → ℤ) →* _).range = f.ker := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      change f (x^2) = 1
      apply Multiplicative.toAdd.injective
      funext i
      change (((x^2).toAdd i : ℤ) : ZMod 2) = 0
      rw [toAdd_pow,Pi.smul_apply,nsmul_eq_mul,ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact dvd_mul_right _ _
    intro x hx
    have dvd (i : I) : (2:ℤ) ∣ x.toAdd i := by
      have hi : (x.toAdd i : ZMod 2) = 0 :=
        congrFun (congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp hx)) i
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hi
    choose z hz using dvd
    refine ⟨Multiplicative.ofAdd z,Multiplicative.toAdd.injective ?_⟩
    change (Multiplicative.ofAdd z ^ 2).toAdd = x.toAdd
    rw [toAdd_pow]
    funext i
    rw [Pi.smul_apply,nsmul_eq_mul,Nat.cast_ofNat]
    exact (hz i).symm
  unfold modSquares
  rw [eq,Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f onto).toEquiv,
    Nat.card_congr (Multiplicative.toAdd : Multiplicative (I → ZMod 2) ≃ _),
    Nat.card_fun,Nat.card_eq_fintype_card (α := ZMod 2),ZMod.card]

end
end ACSP.SquareClasses

