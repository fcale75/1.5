import ACSP.AlbertTensorStar

/-! # The composition identities extend by density -/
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
local notation "q" => quadratic M K
include dense


theorem trace (x : W) : x + s x = (2 * r x) • (1:W) := by
  have eq : (fun z : W => z + s z) = (fun z => (2 * r z) • (1:W)) := by
    apply (image_dense (V := V) K dense).equalizer
      (continuous_id.add (involution_ct M K))
      ((continuous_const.mul (real M K).continuous_of_finiteDimensional).smul continuous_const)
    funext a
    change ι a + s (ι a) = (2 * r (ι a)) • (1:W)
    rw [involution_incl,← map_add,M.trace,map_smulₛₗ,map_mul,map_ofNat,incl_one,real_incl]
  exact congrFun eq x

theorem norm_eq (x : W) : x * s x = q x • (1:W) := by
  have eq : (fun z : W => z * s z) = (fun z => q z • (1:W)) := by
    apply (image_dense (V := V) K dense).equalizer
      (continuous_id.mul (involution_ct M K)) ((quad_ct M K).smul continuous_const)
    funext a
    change ι a * s (ι a) = q (ι a) • (1:W)
    rw [involution_incl,← incl_mul,M.norm_eq,map_smulₛₗ,incl_one,quad_incl]
  exact congrFun eq x

theorem norm_mul (x y : W) : q (x*y) = q x * q y := by
  have h := image_dense (V := V) K dense
  have eq : (fun z : W × W => q (z.1 * z.2)) = (fun z => q z.1 * q z.2) := by
    apply (h.prodMap h).equalizer ((quad_ct M K).comp (continuous_fst.mul continuous_snd))
      (((quad_ct M K).comp continuous_fst).mul ((quad_ct M K).comp continuous_snd))
    funext ⟨a,b⟩
    change q (ι a * ι b) = q (ι a) * q (ι b)
    rw [← incl_mul,quad_incl,M.norm_mul,map_mul,quad_incl,quad_incl]
  exact congrFun eq (x,y)

include M in
omit [CharZero F] in
theorem alternative (x y : W) : x * (x*y) = x*x*y ∧ (x*y)*y = x*(y*y) := by
  have h := image_dense (V := V) K dense
  constructor
  · have eq : (fun z : W × W => z.1 * (z.1*z.2)) = (fun z => z.1*z.1*z.2) := by
      apply (h.prodMap h).equalizer (continuous_fst.mul (continuous_fst.mul continuous_snd))
        ((continuous_fst.mul continuous_fst).mul continuous_snd)
      funext ⟨a,b⟩
      change ι a * (ι a * ι b) = ι a * ι a * ι b
      rw [← incl_mul,← incl_mul,← incl_mul,← incl_mul,M.left]
    exact congrFun eq (x,y)
  have eq : (fun z : W × W => (z.1*z.2)*z.2) = (fun z => z.1*(z.2*z.2)) := by
    apply (h.prodMap h).equalizer ((continuous_fst.mul continuous_snd).mul continuous_snd)
      (continuous_fst.mul (continuous_snd.mul continuous_snd))
    funext ⟨a,b⟩
    change ι a * ι b * ι b = ι a * (ι b * ι b)
    rw [← incl_mul,← incl_mul,← incl_mul,← incl_mul,M.right]
  exact congrFun eq (x,y)

end
end ACSP.Cayley.Composition.Tensor
