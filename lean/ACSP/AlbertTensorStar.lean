import ACSP.AlbertTensorDensity

/-! # Conjugation after completing the field -/
namespace ACSP.Cayley.Composition.Tensor
open Module TensorProduct Double
open scoped TensorProduct
noncomputable section
variable {F V : Type} [Field F] [CharZero F] [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    (M : Composition F V)
    (K : Type) [NontriviallyNormedField K] [CompleteSpace K] [Algebra F K]
local notation "W" => K ⊗[F] V

attribute [local instance] entries normed
variable (dense : DenseRange (algebraMap F K))
local notation "ι" => inclusion (F := F) (V := V) K
attribute [local instance] multiplication
local notation "s" => involution M K
local notation "r" => real M K


include dense in
omit [CharZero F] in
theorem twice : Function.Involutive (involution M K) := by
  have eq : (s) ∘ (s) = id := by
    apply (image_dense (V := V) K dense).equalizer
      ((involution_ct M K).comp (involution_ct M K)) continuous_id
    funext x
    simp only [Function.comp_apply,involution_incl,star_star,id_eq]
  exact congrFun eq

include dense in
omit [CharZero F] in
theorem reverse (x y : W) : s (x*y) = s y * s x := by
  have h := image_dense (V := V) K dense
  have eq : (fun z : W × W => s (z.1*z.2)) = (fun z => s z.2 * s z.1) := by
    apply (h.prodMap h).equalizer ((involution_ct M K).comp (continuous_fst.mul continuous_snd))
      (((involution_ct M K).comp continuous_snd).mul ((involution_ct M K).comp continuous_fst))
    funext ⟨a,b⟩
    change s (ι a * ι b) = s (ι b) * s (ι a)
    rw [← incl_mul,involution_incl,star_mul,involution_incl,involution_incl,incl_mul]
  exact congrFun eq (x,y)

@[instance_reducible] def conjugation : StarRing W where
  star := s
  star_add := map_add _
  star_involutive := twice M K dense
  star_mul := reverse M K dense

def quadratic (x : W) := r (x * s x)

omit [FiniteDimensional F V] [CompleteSpace K] in
theorem quad_incl (x : V) :
    quadratic M K (ι x) = algebraMap F K (M.norm x) := by
  rw [quadratic,involution_incl,← incl_mul,real_incl,M.norm_eq,M.re_smul]
  have h : M.re 1 = 1 := by
    apply mul_left_cancel₀ (two_ne_zero : (2:F) ≠ 0)
    apply smul_left_injective F (one_ne_zero : (1:V) ≠ 0)
    dsimp only
    rw [← M.trace,star_one,mul_one,two_smul]
  rw [h,mul_one]

theorem quad_ct : Continuous (quadratic M K) :=
  (real M K).continuous_of_finiteDimensional.comp (continuous_id.mul (involution_ct M K))

end
end ACSP.Cayley.Composition.Tensor
