import ACSP.GroupProductDimension

/-! # Dimension of any finite power, independently of the chosen product -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Order
noncomputable section
set_option maxHeartbeats 1900000
variable {k : Type} [Field k]
open CategoryTheory.Limits
local notation "S" => Spec (CommRingCat.of k)
open MonoidalCategory CartesianMonoidalCategory
variable [IsAlgClosed k] (E : Over (Spec (CommRingCat.of k))) [GrpObj E] [LocallyOfFiniteType E.hom]

theorem identity_lft (Z : Scheme.{0}) : LocallyOfFiniteType (𝟙 Z) := by infer_instance

theorem power_with_dimension :
    ∀ (J : Type) [Finite J], ∃ (Y : Over S) (_ : GrpObj Y) (_ : LocallyOfFiniteType Y.hom),
      krullDim Y.left = Nat.card J • krullDim E.left ∧ ∃ p : J → (Y ⟶ E),
        Nonempty (IsLimit (Fan.mk (f := fun _ : J => E) Y p)) := by
  intro J _
  induction J using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨Y,g,pr,dim,p,⟨prod⟩⟩ := ih
    refine ⟨Y,g,pr,by rw [dim,Nat.card_congr e],fun j => p (e.symm j),⟨?_⟩⟩
    refine Fan.IsLimit.mk _ (fun s => Fan.IsLimit.lift prod (fun j => s.proj (e j))) ?_ ?_
    · intro s j
      exact (Fan.IsLimit.fac prod (fun i => s.proj (e i)) (e.symm j)).trans
        (congrArg s.proj (e.apply_symm_apply j))
    intro s f h
    apply Fan.IsLimit.hom_ext prod
    intro i
    rw [Fan.IsLimit.fac]
    change f ≫ p i = _
    have hi : f ≫ p (e.symm (e i)) = s.proj (e i) := h (e i)
    rwa [e.symm_apply_apply] at hi
  | h_empty =>
    refine ⟨𝟙_ _,inferInstance,?_,?_,fun i => PEmpty.elim i,⟨?_⟩⟩
    · rw [Over.tensorUnit_hom]
      exact identity_lft _
    · rw [Over.tensorUnit_left,dim_field]
      simp
    exact Fan.IsLimit.mk _ (fun s => toUnit s.pt) (fun _ i => PEmpty.elim i)
      (fun _ _ _ => toUnit_unique _ _)
  | @h_option I _ ih =>
    obtain ⟨Y,g,pr,dim,p,⟨prod⟩⟩ := ih
    let q : Option I → (E ⊗ Y ⟶ E)
      | none => fst E Y
      | some i => snd E Y ≫ p i
    refine ⟨E ⊗ Y,inferInstance,?_,?_,q,⟨?_⟩⟩
    · rw [Over.tensorObj_hom]
      infer_instance
    · let := Fintype.ofFinite I
      rw [group_dimension_product,dim,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
        Fintype.card_option,succ_nsmul,add_comm]
    refine Fan.IsLimit.mk _ (fun s => lift (s.proj none)
      (Fan.IsLimit.lift prod fun i => s.proj (some i))) ?_ ?_
    · rintro s (_|i)
      · exact lift_fst _ _
      change _ ≫ snd E Y ≫ p i = _
      rw [← Category.assoc,lift_snd]
      exact Fan.IsLimit.fac prod _ i
    intro s f h
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
      exact h none
    rw [lift_snd]
    apply Fan.IsLimit.hom_ext prod
    intro i
    rw [Category.assoc,Fan.IsLimit.fac]
    exact h (some i)

theorem group_power_dimension {J : Type} [Fintype J] {P : Over S}
    (p : J → (P ⟶ E)) (hp : IsLimit (Fan.mk (f := fun _ : J => E) P p)) :
    ((krullDim P.left).unbotD 0).toNat =
      Fintype.card J * ((krullDim E.left).unbotD 0).toNat := by
  obtain ⟨Y,_,_,dim,q,⟨hq⟩⟩ := power_with_dimension E J
  let e : P ≅ Y := hp.conePointUniqueUpToIso hq
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  obtain ⟨n,hn⟩ := group_dimension_nat E
  rw [finite_dimension e.hom.left,dim,hn,Nat.card_eq_fintype_card,nsmul_eq_mul,
    ← Nat.cast_mul]
  simp

end
end ACSP.Inversion.ProjectivePair.Cech
