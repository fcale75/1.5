import ACSP.GeneratedQuaternion
import ACSP.SquareClasses

/-!
# Ramification is open in the two quaternion parameters

At a nonzero pair of parameters the two square classes are locally
constant. Rescaling the two generators gives the explicit isomorphism
of quaternion algebras, including their involutions.
-/
namespace ACSP.Cayley
open QuaternionAlgebra Filter Topology
open scoped Quaternion
noncomputable section

variable {F : Type} [Field F] {a b c d : F} (s t : F)

def scale : ℍ[F,c,d] →ₗ[F] ℍ[F,a,b] where
  toFun x := ⟨x.re,s * x.imI,t * x.imJ,s * t * x.imK⟩
  map_add' := by rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩; simp [mk_add_mk,mul_add]
  map_smul' := by
    rintro k ⟨r,u,v,w⟩
    simp only [smul_mk,smul_eq_mul,RingHom.id_apply]
    ext <;> dsimp <;> ring

theorem scale_bijective (hs : s ≠ 0) (ht : t ≠ 0) :
    Function.Bijective (scale (c := c) (d := d) (a := a) (b := b) s t) := by
  constructor
  · rintro ⟨r,u,v,w⟩ ⟨r',u',v',w'⟩ e
    simpa [scale,hs,ht] using e
  · rintro ⟨r,u,v,w⟩
    exact ⟨⟨r,u/s,v/t,w/(s*t)⟩,by simp [scale,hs,ht,mul_div_cancel₀]⟩

def change (hs : s ≠ 0) (ht : t ≠ 0) (hc : c = a * s ^ 2) (hd : d = b * t ^ 2) :
    ℍ[F,c,d] ≃ₐ[F] ℍ[F,a,b] := by
  refine AlgEquiv.ofLinearEquiv (LinearEquiv.ofBijective (scale s t)
    (scale_bijective s t hs ht)) ?_ ?_
  · change scale s t (1 : ℍ[F,c,d]) = (1 : ℍ[F,a,b])
    ext <;> simp [scale]
  · rintro ⟨r,u,v,w⟩ ⟨x,y,z,l⟩
    simp only [LinearEquiv.ofBijective_apply,scale,LinearMap.coe_mk,AddHom.coe_mk,
      mk_mul_mk,hc,hd]
    ext <;> dsimp <;> ring

theorem change_star (hs : s ≠ 0) (ht : t ≠ 0) (hc : c = a * s ^ 2) (hd : d = b * t ^ 2)
    (x : ℍ[F,c,d]) : change s t hs ht hc hd (star x) = star (change s t hs ht hc hd x) := by
  change (scale s t (star x) : ℍ[F,a,b]) = star (scale s t x)
  ext <;> simp [scale]

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]

theorem division_near {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (div : NoZeroDivisors ℍ[K,a,b]) :
    ∀ᶠ p in 𝓝 (a,b), p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ NoZeroDivisors ℍ[K,p.1,p.2] := by
  filter_upwards [(continuous_fst.tendsto (a,b)).eventually (LocalPower.square_near ha),
    (continuous_snd.tendsto (a,b)).eventually (LocalPower.square_near hb)] with p e f
  obtain ⟨s,hs,cs⟩ := e
  obtain ⟨t,ht,dt⟩ := f
  let ι := change s t hs ht cs dt
  exact ⟨cs.symm ▸ mul_ne_zero ha (pow_ne_zero _ hs),
    dt.symm ▸ mul_ne_zero hb (pow_ne_zero _ ht),
    ι.injective.noZeroDivisors ι (map_zero _) (map_mul _)⟩

end
end ACSP.Cayley
