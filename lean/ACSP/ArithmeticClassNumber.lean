import ACSP.DescentArithmetic

/-! # Passing from the class number and one finitely generated integral group to arithmetic finiteness -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Subgroup
noncomputable section
variable {Γ A : Type} [Group Γ] [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    (ι : Γ →* A) (J : Subgroup Γ)

theorem compact_relative_index {S : Set A} (cp : IsCompact S)
    (bd : ∀ γ ∈ J, ι γ ∈ S) (U : OpenSubgroup A) :
    (U.toSubgroup.comap ι).IsFiniteRelIndex J := by
  let V := (U.toSubgroup.comap ι).subgroupOf J
  let _ : DiscreteTopology (A ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
  let T := (QuotientGroup.mk : A → A ⧸ U.toSubgroup) '' S
  have : Finite T := (cp.image QuotientGroup.continuous_mk).finite_of_discrete.to_subtype
  choose s hs using QuotientGroup.mk_surjective (s := V)
  rw [isFiniteRelIndex_iff_finiteIndex,finiteIndex_iff_finite_quotient]
  let f : (J ⧸ V) → T := fun q => ⟨QuotientGroup.mk (ι (s q).val),_,bd _ (s q).property,rfl⟩
  apply Finite.of_injective f
  intro q r e
  have h : (ι (s q).val)⁻¹ * ι (s r).val ∈ U.toSubgroup :=
    QuotientGroup.eq.mp (congrArg Subtype.val e)
  rw [← hs q,← hs r]
  apply QuotientGroup.eq.mpr
  change ι ((s q).val⁻¹ * (s r).val) ∈ U.toSubgroup
  rw [map_mul,map_inv]
  exact h

theorem ArithmeticFiniteness.of_class_number [Group.FG J]
    (K : Subgroup A) (kc : IsCompact (K : Set A))
    (fin : Finite (DoubleCoset.Quotient (ι.range : Set A) K))
    {S : Set A} (cp : IsCompact S) (bd : ∀ γ ∈ J, ι γ ∈ S)
    (U : OpenSubgroup A) (uc : IsCompact (U : Set A)) (le : U.toSubgroup.comap ι ≤ J) :
    ArithmeticFiniteness ι := by
  constructor
  · let Q := DoubleCoset.Quotient (ι.range : Set A) K
    let s : Q → A := fun q => q.out
    refine ⟨⋃ q, (fun x => s q * x) '' (K : Set A),
      isCompact_iUnion fun _ => kc.image (continuous_const.mul continuous_id),?_⟩
    intro x
    let q := DoubleCoset.mk ι.range K x
    have eq : DoubleCoset.mk ι.range K (s q) = DoubleCoset.mk ι.range K x := Quotient.out_eq q
    obtain ⟨_,⟨γ,rfl⟩,k,hk,e⟩ := DoubleCoset.eq.mp eq
    exact ⟨γ,s q * k,Set.mem_iUnion.mpr ⟨q,k,hk,rfl⟩,e.trans (mul_assoc _ _ _)⟩
  refine ⟨U,uc,Cosets.fg_interchange J _ (compact_relative_index ι J cp bd U) ?_⟩
  rw [isFiniteRelIndex_iff_relIndex_ne_zero,relIndex_eq_one.mpr le]
  exact one_ne_zero

end
end ACSP.Picard.Sim.Ball.DoubleCosets
