import ACSP.BinaryPlaneSum
import ACSP.CommonBinaryPlane

/-! # A perpendicular of prescribed length in the five-dimensional form

For q(s,x) = s² + k N(x), the perpendicular to (0,1) has x pure.
After dividing by k it represents every totally positive scalar, even
when the distinguished real embedding sends k to a negative number. -/
namespace ACSP.QuadraticForms
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum Hermitian
attribute [local instance] Hermitian.PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "ι" v:max => algebraMap F (HeightOneSpectrum.adicCompletion F v)

theorem four_positive {a b c t : F} (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0)
    (nt : t ≠ 0) (pt : Positive t) : Four 1 a b c t := by
  apply quaternary_everywhere nb nc nt pt
  intro v
  have h := local_binary_sum v (a := -((ι v) a)) (b := (ι v) b)
    (neg_ne_zero.mpr ((map_ne_zero _).mpr na)) ((map_ne_zero _).mpr nb)
    (div_ne_zero (neg_ne_zero.mpr nc) nb) ((ι v) t)
  rwa [map_one,← neg_neg ((ι v) a),show (ι v) c =
      -((ι v) b * (ι v) (-c/b)) by
        have n := (map_ne_zero (ι v)).mpr nb
        rw [map_div₀,map_neg]
        field_simp]

variable {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) (hd : B.definite)
open scoped Quaternion

include hd in
theorem perpendicular_length {k c : F} (nk : k ≠ 0) (nc : c ≠ 0) (pc : Positive c) :
    ∃ (s : F) (p : D), star p = -p ∧ s^2 + k * B.nrd p = k*c := by
  have na := B.first_ne
  have nb := B.second_ne
  have pos : Positive (c / -B.a) := fun τ => by
    rw [map_div₀,map_neg]
    exact div_pos (pc τ) (neg_pos.mpr (hd τ).1)
  obtain ⟨x,y,z,s,h⟩ := four_positive
    (div_ne_zero (neg_ne_zero.mpr nb) (neg_ne_zero.mpr na))
    (neg_ne_zero.mpr nb) (inv_ne_zero (mul_ne_zero nk (neg_ne_zero.mpr na)))
    (div_ne_zero nc (neg_ne_zero.mpr na)) pos
  let u : ℍ[F,B.a,B.b] := ⟨0,x,y,z⟩
  refine ⟨s,B.equiv.symm u,B.equiv.injective ?_,?_⟩
  · rw [B.conj,map_neg,AlgEquiv.apply_symm_apply]
    ext <;> simp [u]
  rw [B.nrd_formula,AlgEquiv.apply_symm_apply]
  change s^2 + k * (0^2 + -B.a*x^2 + -B.b*y^2 + -B.a * -B.b * z^2) = k*c
  field_simp at h
  linear_combination -h

include hd in
theorem common_perpendicular [IsTotallyReal F] (σ : F →+* ℝ) {k a b : F}
    (nk : k ≠ 0) (pa : Positive a) (pb : Positive b) :
    ∃ (x y s : F) (p : D), star p = -p ∧
      s^2 + k * B.nrd p = k*(a-x^2) ∧ a-x^2 = b-y^2 ∧ Positive (a-x^2) := by
  obtain ⟨c,x,y,pc,hx,hy⟩ := common_binary_plane σ pa pb
  obtain ⟨s,p,hp,h⟩ := perpendicular_length B hd nk ((map_ne_zero σ).mp (pc σ).ne') pc
  refine ⟨x,y,s,p,hp,?_⟩
  rwa [show a-x^2 = c by linear_combination -hx,
    show b-y^2 = c by linear_combination -hy,and_iff_right h,and_iff_right rfl]

end
end ACSP.QuadraticForms
