import ACSP.DualFunctions

/-!
# The invariant product

At t evaluate every function in the first space, after applying A.
This gives a functional on that space. Transfer it to the second
space by duality, apply B, and evaluate at t again. Expansion in
any basis gives exactly the sum in the paper.
-/
namespace ACSP.Balls
open ClassSet Module
noncomputable section
variable {T K k : Type} [Group T] [Group K] [Field k] {j : K →* T}
    {W Z : Submodule k (T → k)} (d : Dual k W ≃ₗ[k] Z)
    (A : W →ₗ[k] T → k) (B : Z →ₗ[k] T → k)

def valueAt (A : W →ₗ[k] T → k) (t : T) : Dual k W := (LinearMap.proj t).comp A

def product (t : T) : k := B (d (valueAt A t)) t

omit [Group T] in
theorem product_eq_sum {I : Type} [Fintype I] [DecidableEq I] (b : Basis I k W) :
    product d A B = ∑ i, A (b i) * B (d (b.dualBasis i)) := by
  funext t
  unfold product
  conv => lhs; arg 2; arg -1; rw [← b.dualBasis.sum_repr (valueAt A t)]
  simp only [map_sum,map_smul,Basis.dualBasis_repr,Finset.sum_apply,Pi.smul_apply,Pi.mul_apply,
    smul_eq_mul]
  rfl

theorem product_fixed (H : Paired j W Z)
    (dual : ∀ g : K, ∀ φ : Dual k W,
      d (φ.comp (H.first.act g⁻¹).toLinearMap) = H.second.act g (d φ))
    (ha : ∀ g y, A (H.first.act g y) = right k (j g) (A y))
    (hb : ∀ g y, B (H.second.act g y) = right k (j g) (B y))
    (g : K) (t : T) : product d A B (t*j g) = product d A B t := by
  have eq : valueAt A t = (valueAt A (t*j g)).comp (H.first.act g⁻¹).toLinearMap := by
    ext y
    change A y t = A (H.first.act g⁻¹ y) (t*j g)
    rw [ha]
    change A y t = A y (t*j g*j g⁻¹)
    rw [map_inv,mul_inv_cancel_right]
  unfold product
  conv => rhs; rw [eq,dual,hb]
  rfl

omit [Group T] in
theorem product_character (t u : T) (a b : k)
    (ha : ∀ y, A y u = a * A y t) (hb : ∀ y, B y u = b * B y t) :
    product d A B u = a * b * product d A B t := by
  have e : valueAt A u = a • valueAt A t := LinearMap.ext ha
  unfold product
  rw [e,map_smul,map_smul,Pi.smul_apply,smul_eq_mul,hb,mul_assoc]

variable [TopologicalSpace T] {Δ : Subgroup T}

theorem product_automorphic [FiniteDimensional k W]
    (ha : ∀ y, A y ∈ functions k Δ) (hb : ∀ y, B y ∈ functions k Δ) :
    product d A B ∈ functions k Δ := by
  rw [product_eq_sum d A B (finBasis k W)]
  apply Submodule.sum_mem
  intro i _
  refine ⟨(ha _).1.mul (hb _).1,?_⟩
  intro δ h t
  simp only [Pi.mul_apply,(ha _).2 δ h,(hb _).2 δ h]

end
end ACSP.Balls
