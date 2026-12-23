import ACSP.HurwitzSimilarityAction

/-! A rational similitude has the same multiplier in an isometric frame. -/
namespace ACSP.Hermitian.Form
noncomputable section
variable {F D X Y : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    [AddCommGroup X] [Module D X] [AddCommGroup Y] [Module D Y]
    {H : Form D X} {K : Form D Y} (f : X ≃ₗ[D] Y)
    (iso : ∀ x y, K.h (f x) (f y) = H.h x y) (α : H.group ≃* K.group)
    (act : ∀ g x, (α g).val (f x) = f (g.val x))

include iso act in
theorem similarity_in_frame {s : Fˣ} (T : Y ≃ₗ[D] Y)
    (sim : ∀ x y, K.h (T x) (T y) = s.val • K.h x y) :
    ∃ (R : X ≃ₗ[D] X) (h : ∀ x y, H.h (R x) (R y) = s.val • H.h x y),
      ∀ g, α (H.similarityAction R h g) = K.similarityAction T sim (α g) := by
  let R := (f.trans T).trans f.symm
  have comm (x) : f (R x) = T (f x) := f.apply_symm_apply _
  have h (x y) : H.h (R x) (R y) = s.val • H.h x y := by
    rw [← iso,comm,comm,sim,iso]
  refine ⟨R,h,fun g => ?_⟩
  apply Subtype.ext
  apply LinearEquiv.ext
  intro y
  obtain ⟨z,rfl⟩ := T.surjective y
  obtain ⟨x,rfl⟩ := f.surjective z
  rw [similarity_action,act,← comm,act,similarity_action,comm]

end
end ACSP.Hermitian.Form
