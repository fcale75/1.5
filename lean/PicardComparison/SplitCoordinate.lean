import PowerFan

/-! # Separate one elliptic coordinate from a product -/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
set_option maxHeartbeats 2200000
variable {k J I : Type} [Field k] {X E Y : Over (Spec (CommRingCat.of k))}
  (p : J → (X ⟶ E)) (l : IsLimit (Fan.mk (f := fun _ : J => E) X p))

def reindex_fan (e : I ≃ J) (l : IsLimit (Fan.mk (f := fun _ : J => E) X p)) :
    IsLimit (Fan.mk (f := fun _ : I => E) X (fun i => p (e i))) := by
  refine Fan.IsLimit.mk _ (fun s => Fan.IsLimit.lift l (fun j => s.proj (e.symm j))) ?_ ?_
  · intro s i
    exact (fan_proj p l (fun j => s.proj (e.symm j)) (e i)).trans
      (congrArg s.proj (e.symm_apply_apply i))
  intro s m h
  apply Fan.IsLimit.hom_ext l
  intro j
  rw [Fan.IsLimit.fac]
  have eq : m ≫ p (e (e.symm j)) = s.proj (e.symm j) := h (e.symm j)
  rwa [e.apply_symm_apply] at eq

include l in
theorem empty_fan [IsEmpty J] (v : Y ⟶ X) :
    IsPullback (Over.Hom.left (𝟙 Y)) v.left Y.hom X.hom := by
  apply Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk (𝟙 Y) v)
  refine BinaryFan.isLimitMk (fun s => s.fst) (fun s => Category.comp_id _) ?_ ?_
  · intro s
    apply Fan.IsLimit.hom_ext l
    intro j
    exact isEmptyElim j
  · intro s m h _
    simpa using h

include l in
theorem split_coordinate (q : Option J → (Y ⟶ E))
    (h : IsLimit (Fan.mk (f := fun _ : Option J => E) Y q)) :
    ∃ v : Y ⟶ X, (∀ j, v ≫ p j = q (some j)) ∧
      IsPullback (q none).left v.left E.hom X.hom := by
  let v := Fan.IsLimit.lift l (fun j => q (some j))
  have hv (j : J) : v ≫ p j = q (some j) := fan_proj p l _ j
  refine ⟨v,hv,?_⟩
  apply Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk (q none) v)
  let r (s : BinaryFan E X) : Option J → (s.pt ⟶ E)
    | none => s.fst
    | some j => s.snd ≫ p j
  refine BinaryFan.isLimitMk (fun s => Fan.IsLimit.lift h (r s)) ?_ ?_ ?_
  · intro s
    exact fan_proj q h (r s) none
  · intro s
    apply Fan.IsLimit.hom_ext l
    intro j
    change (_ ≫ v) ≫ p j = s.snd ≫ p j
    rw [Category.assoc,hv]
    exact fan_proj q h (r s) (some j)
  · intro s m e f
    apply Fan.IsLimit.hom_ext h
    intro i
    rw [Fan.IsLimit.fac]
    cases i with
    | none => exact e
    | some j =>
      change m ≫ q (some j) = s.snd ≫ p j
      rw [← hv,← Category.assoc,f]

end
end ACSP.Polarization.Snapper
