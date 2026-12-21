import ACSP.SymbolGenerator

/-! # The order of the group of symplectic symbols divides p minus one -/
namespace ACSP.Sp.RankOne
open Picard Picard.Sim IsLocalRing Kernel
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {I : Type} [Fintype I] [DecidableEq I] (i : I)
    [MeasurableSpace (GroupSp I ℚ_[p])]
local notation "U" => units p
local notation "P" => primeUnit p

variable [BorelSpace (GroupSp I ℚ_[p])]

theorem torsion_card {A : Type} [AddGroup A] (f : A →+ Kernel.Circle)
    (hf : Function.Injective f) {n : ℕ} (hn : 0 < n) (e : ∀ a, n • f a = 0) :
    Nat.card A ∣ n := by
  let g : Kernel.Circle := ((1 / (n:ℝ) : ℝ) : AddCircle (1:ℝ))
  have eq (m : ℕ) :
      m • g = (((m:ℝ) / n * 1 : ℝ) : AddCircle (1:ℝ)) := by
    unfold g
    rw [← AddCircle.coe_nsmul,nsmul_eq_mul,mul_one,mul_one_div]
  have sub (a : A) : f a ∈ AddSubgroup.zmultiples g := by
    obtain ⟨m,_,hm⟩ := (AddCircle.nsmul_eq_zero_iff hn).mp (e a)
    rw [← hm,← eq]
    exact AddSubgroup.nsmul_mem_zmultiples _ _
  have inj : Function.Injective (f.codRestrict _ sub) :=
    fun _ _ h => hf (congrArg Subtype.val h)
  apply (AddSubgroup.card_dvd_of_injective _ inj).trans
  rw [Nat.card_zmultiples,addOrderOf_dvd_iff_nsmul_eq_zero,eq,
    div_self (Nat.cast_ne_zero.mpr hn.ne'),one_mul]
  exact AddCircle.coe_period _

theorem symbol_order (hp : p ≠ 2) :
    Nat.card (symbol (K := ℚ_[p]) i).range ∣ p - 1 := by
  obtain ⟨g,hg⟩ := unit_generator hp
  let f : (symbol (K := ℚ_[p]) i).range →+ Kernel.Circle :=
    { toFun := fun w => w.val P (U g)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨w,x,rfl⟩ h
    exact Subtype.ext (generator_zero i x hp hg h)
  apply torsion_card f inj (Nat.sub_pos_of_lt (Fact.out (p := p.Prime)).one_lt)
  rintro ⟨w,x,rfl⟩
  exact residue_order i x hp g

theorem local_order_of_injective (hp : p ≠ 2)
    (inj : Function.Injective (symbol (K := ℚ_[p]) i)) :
    Nat.card (BorelKernel (1 : Unit →* GroupSp I ℚ_[p])) ∣ p - 1 := by
  apply dvd_trans _ (symbol_order i hp)
  apply AddSubgroup.card_dvd_of_injective (symbol i).rangeRestrict
  exact fun _ _ h => inj (congrArg Subtype.val h)

end
end ACSP.Sp.RankOne

