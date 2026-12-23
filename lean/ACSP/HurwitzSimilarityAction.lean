import ACSP.HurwitzScalarCubic

/-! # Conjugation by a similarity on a left Hermitian space -/
namespace ACSP.Hermitian.Form
noncomputable section
variable {D V F : Type*} [Ring D] [StarRing D] [AddCommGroup V] [Module D V]
    [Field F] [Algebra F D] (H : Form D V)
    (T : V ≃ₗ[D] V) {s : Fˣ}
    (sim : ∀ x y, H.h (T x) (T y) = s.val • H.h x y)

include sim in
theorem similarity_mem (g : V ≃ₗ[D] V) :
    MulAut.conj T g ∈ H.group ↔ g ∈ H.group := by
  have e (x : V) : MulAut.conj T g (T x) = T (g x) := by
    change T (g (T.symm (T x))) = _
    rw [T.symm_apply_apply]
  constructor
  · intro h x y
    have t := h (T x) (T y)
    rw [e,e,sim,sim] at t
    exact (smul_right_injective D s.ne_zero) t
  intro h x y
  obtain ⟨x,rfl⟩ := T.surjective x
  obtain ⟨y,rfl⟩ := T.surjective y
  rw [e,e,sim,sim,h x y]

def similarityAction : H.group ≃* H.group where
  toFun g := ⟨MulAut.conj T g.val,(similarity_mem H T sim _).mpr g.property⟩
  invFun g := ⟨(MulAut.conj T).symm g.val,(similarity_mem H T sim _).mp
    (by rw [MulEquiv.apply_symm_apply]; exact g.property)⟩
  left_inv g := Subtype.ext ((MulAut.conj T).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((MulAut.conj T).apply_symm_apply g.val)
  map_mul' g h := Subtype.ext (map_mul (MulAut.conj T) g.val h.val)

theorem similarity_action (g : H.group) (x : V) :
    (H.similarityAction T sim g).val (T x) = T (g.val x) := by
  change T (g.val (T.symm (T x))) = _
  rw [T.symm_apply_apply]

end
end ACSP.Hermitian.Form
