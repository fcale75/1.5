import ACSP.ImageDensity

/-! # Exact counts for a union of classes in a quotient -/
namespace ACSP.Counting
open Filter Topology
open scoped Classical
noncomputable section
variable {Q G A H : Type} [Group G] [Group A] [Group H]


theorem quotient_card (p : A →* H) (onto : Function.Surjective p) (B : Set H) :
    Nat.card {a : A // p a ∈ B} = Nat.card B * Nat.card p.ker := by
  have fibers (b : B) : Nonempty ({a : A // p a = b.val} ≃ p.ker) := by
    obtain ⟨x,hx⟩ := onto b.val
    rw [← hx]
    exact ⟨p.fiberEquivKer x⟩
  let split : {a : A // p a ∈ B} ≃ Σ b : B, {a : A // p a = b.val} :=
    { toFun := fun a => ⟨⟨p a.val,a.property⟩,a.val,rfl⟩
      invFun := fun z => ⟨z.2.val,z.2.property.symm ▸ z.1.property⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨b,hb⟩,⟨a,ha⟩⟩
        change p a = b at ha
        subst b
        rfl }
  rw [← Nat.card_prod]
  exact Nat.card_congr (split.trans ((Equiv.sigmaCongrRight (fun b => (fibers b).some)).trans
    (Equiv.sigmaEquivProd _ _)))

theorem product_card (p : A →* H) (onto : Function.Surjective p) (B : Set H) (T : Type) :
    Nat.card {a : A × T // p a.1 ∈ B} = Nat.card B * Nat.card p.ker * Nat.card T := by
  have e : {a : A × T // p a.1 ∈ B} ≃ {a : A // p a ∈ B} × T :=
    { toFun := fun x => (⟨x.val.1,x.property⟩,x.val.2)
      invFun := fun x => ⟨(x.1.val,x.2),x.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_prod,quotient_card p onto B]

theorem count_image [Finite A] [Finite H] {T : Type} [Finite T]
    (e : A × T ↪ Q) [Fintype (A × T)] (p : A →* H) (onto : Function.Surjective p)
    (B : Set H) (S : Set Q) (test : ∀ x, e x ∈ S ↔ p x.1 ∈ B) :
    (((Finset.univ.map e).filter (· ∈ S)).card : ℝ) * Nat.card H =
      Nat.card B * ((Finset.univ.map e).card : ℝ) := by
  have part : ((Finset.univ.map e).filter (· ∈ S)).card =
      Nat.card B * Nat.card p.ker * Nat.card T := by
    rw [Finset.filter_map,Finset.card_map,← Fintype.card_subtype,← Nat.card_eq_fintype_card,
      ← product_card p onto B T]
    exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) test)
  have total : (Finset.univ.map e).card = Nat.card H * Nat.card p.ker * Nat.card T := by
    rw [Finset.card_map,Finset.card_univ,← Nat.card_eq_fintype_card]
    rw [Nat.card_prod,Subgroup.card_eq_card_quotient_mul_card_subgroup p.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective p onto).toEquiv]
  rw [part,total]
  push_cast
  ring

end
end ACSP.Counting
