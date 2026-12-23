import ACSP.DepthAway
import ACSP.IntegerKernel

/-! # Changing the adelic action by a rational inner automorphism

The subgroup specifying the condition away from the chosen place
is open and closed. Density allows the normalizing condition to be
checked just on the rational points.
-/
namespace ACSP.Sp.Parameter.Depth.Tower
open Arithmetic
noncomputable section
variable {S G : Type} [Group S] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {δ : S →* G} {U : OpenSubgroup G}
    {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} (D : Tower δ U I O)

def conjugateAfter (a : G) (e : G ≃ₜ* G) : G ≃ₜ* G where
  toMulEquiv := e.toMulEquiv.trans (MulAut.conj a)
  continuous_toFun := (continuous_const.mul e.continuous).mul continuous_const
  continuous_invFun := e.symm.continuous.comp
    ((continuous_const.mul continuous_id).mul continuous_const)

def actIso (g : GroupSp I P) : Vec I P ≃ₗ[P] Vec I P where
  toFun := act g
  invFun := act g⁻¹
  left_inv x := by rw [← act_mul,inv_mul_cancel,act_one]
  right_inv x := by rw [← act_mul,mul_inv_cancel,act_one]
  map_add' x y := Matrix.mulVec_add _ _ _
  map_smul' a x := Matrix.mulVec_smul _ _ _

theorem normalizer_of_inner (f r : S ≃* S) (a : S) (e : G ≃ₜ* G)
    (rat : ∀ x, f x = a * r x * a⁻¹) (sq : ∀ x, δ (r x) = e (δ x))
    (away : ∀ x, δ (f x) ∈ D.B ↔ δ x ∈ D.B)
    {s : Pˣ} (T : Vec I P ≃ₗ[P] Vec I P)
    (mult : ∀ x y, form (T x) (T y) = s.val * form x y)
    (local_eq : ∀ g x, T (act (D.place.proj g) x) = act (D.place.proj (e g)) (T x)) :
    Nonempty (D.Normalizer s) := by
  let E := conjugateAfter (δ a) e
  have square (x : S) : δ (f x) = E (δ x) := by
    change _ = δ a * e (δ x) * (δ a)⁻¹
    rw [rat,map_mul,map_mul,map_inv,sq]
  let z := D.place.proj (δ a)
  refine ⟨⟨f,E,square,?_,T.trans (actIso z),?_,?_⟩⟩
  · have cl : IsClopen (D.B : Set G) := ⟨D.B.isClosed,D.B.isOpen⟩
    apply Principal.dense_iff D.dense (cl.preimage E.continuous) cl
    intro x
    change E (δ x) ∈ D.B ↔ δ x ∈ D.B
    rw [← square,away]
  · intro x y
    exact (preserved z (T x) (T y)).trans (mult x y)
  intro g x
  change act z (T (act (D.place.proj g) x)) =
    act (D.place.proj (δ a * e g * (δ a)⁻¹)) (act z (T x))
  rw [local_eq,map_mul,map_mul,map_inv,← act_mul,← act_mul]
  simp [z,mul_assoc]

end
end ACSP.Sp.Parameter.Depth.Tower
