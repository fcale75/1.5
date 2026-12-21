import ACSP.HyperbolicScaling

/-! # The diagonal isometry group over arbitrary commutative algebras -/
namespace ACSP.Hermitian.ScalarPoints
open scoped Quaternion
noncomputable section
variable {K R S T I : Type} [Field K] [CommRing R] [CommRing S] [CommRing T]
    (a b : K) (s : K →+* R) (t : K →+* S) (u : K →+* T)

abbrev Coeff := ℍ[R,s a,s b]

def change (f : R →+* S) (hf : f.comp s = t) : Coeff a b s →+* Coeff a b t where
  toFun z := ⟨f z.re,f z.imI,f z.imJ,f z.imK⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' z w := by ext <;> simp
  map_mul' z w := by subst t; ext <;> simp

theorem change_comp (f : R →+* S) (hf : f.comp s = t) (g : S →+* T) (hg : g.comp t = u)
    (z : Coeff a b s) :
    change a b t u g hg (change a b s t f hf z) =
      change a b s u (g.comp f) (by rw [RingHom.comp_assoc,hf,hg]) z := rfl

variable {s t u} {a b}
theorem change_star (f : R →+* S) (hf : f.comp s = t) (z : Coeff a b s) :
    change a b s t f hf (star z) = star (change a b s t f hf z) := by
  ext <;> simp [change]

variable (a b s t)
theorem change_scalar (f : R →+* S) (hf : f.comp s = t) (x : R) :
    change a b s t f hf (algebraMap R (Coeff a b s) x) =
      algebraMap S (Coeff a b t) (f x) := by
  change change a b s t f hf (↑x) = ↑(f x)
  ext <;> simp [change]

theorem scalar_star (x : R) :
    star (algebraMap R (Coeff a b s) x) = algebraMap R (Coeff a b s) x :=
  QuaternionAlgebra.star_coe x

variable [Fintype I] (d : I → Kˣ)
def diagonal : Form (Coeff a b s) (I → Coeff a b s) where
  h x y := ∑ i, x i * algebraMap R (Coeff a b s) (s (d i).val) * star (y i)
  add x y z := by simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  mul r x y := by simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
  symm x y := by simp only [star_sum,star_mul,star_star,scalar_star,mul_assoc]

theorem change_form (f : R →+* S) (hf : f.comp s = t) (x y : I → Coeff a b s) :
    let g := change a b s t f hf
    (diagonal a b t d).h (g ∘ x) (g ∘ y) = g ((diagonal a b s d).h x y) := by
  subst t
  simp only [diagonal,map_sum,map_mul,change_star,change_scalar,Function.comp_apply,
    RingHom.comp_apply]

variable {a b s t d}

theorem change_pair (f : R →+* S) (hf : f.comp s = t)
    {x y : I → Coeff a b s} (h : (diagonal a b s d).HyperbolicPair x y) :
    let g := change a b s t f hf
    (diagonal a b t d).HyperbolicPair (g ∘ x) (g ∘ y) := by
  simp only [Form.HyperbolicPair,change_form,h.1,h.2.1,h.2.2.1,h.2.2.2,map_one,map_zero,and_self]

theorem change_scale (f : R →+* S) (hf : f.comp s = t)
    (x y z : I → Coeff a b s) (r l : R) :
    let g := change a b s t f hf
    g ∘ (diagonal a b s d).pairScale x y
        (algebraMap R (Coeff a b s) r) (algebraMap R (Coeff a b s) l) z =
      (diagonal a b t d).pairScale (g ∘ x) (g ∘ y)
        (algebraMap S (Coeff a b t) (f r)) (algebraMap S (Coeff a b t) (f l)) (g ∘ z) := by
  funext i
  simp only [Form.pairScale,LinearMap.coe_mk,AddHom.coe_mk,change_form,Function.comp_apply,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,map_sub,map_one,change_scalar]

end
end ACSP.Hermitian.ScalarPoints
