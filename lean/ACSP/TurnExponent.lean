import ACSP.ReversalLines
import ACSP.PerpendicularBasis

/-!
# The abelianization has exponent dividing four

On an orthogonal triple turn each vector by the same norm-one
quaternion. Every pair can be reversed by conjugation. Thus each
pair has square one in an abelian quotient. Multiplying two such
equations and dividing by the third kills the fourth power on
the original line.
-/
namespace ACSP.Hermitian.Reversal
open QuaternionModel Module
noncomputable section
variable {F D V A : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    [AddCommGroup V] [Module D V] {H : Form D V} {B : QuaternionModel F D}
    {e f : V} {u : D} [CommGroup A]

theorem triple {a b c : A} (ab : (a*b)^2 = 1) (ac : (a*c)^2 = 1)
    (bc : (b*c)^2 = 1) : a^4 = 1 := by
  have h : a^4 * (b*c)^2 = (a*b)^2 * (a*c)^2 := by
    rw [show 4 = 2+2 from rfl,pow_add,mul_pow,mul_pow,mul_pow]
    exact mul_mul_mul_comm _ _ _ _
  rwa [bc,ab,ac,mul_one,mul_one] at h

variable [CharZero F] [CharZero D] (norms : PositiveNorms F) (hd : B.definite)
    (χ : H.group →* A)
local notation "ι" => algebraMap F D

include hd norms in
theorem pair_square (he : H.h e e ≠ 0) (hf : H.h f f ≠ 0) (ef : H.h e f = 0)
    (one : u * star u = 1) {g r : H.group} (a : Turn H e u g) (b : Turn H f u r) :
    (χ g * χ r)^2 = 1 := by
  obtain ⟨l,el⟩ := B.fixed (H.symm e e).symm
  obtain ⟨m,em⟩ := B.fixed (H.symm f f).symm
  have nl : l ≠ 0 := (map_ne_zero (ι)).mp (el.symm ▸ he)
  have nm : m ≠ 0 := (map_ne_zero (ι)).mp (em.symm ▸ hf)
  let k := m/l
  have nk : k ≠ 0 := div_ne_zero nm nl
  have eq : H.h f f = ι k * ι l := by unfold k; rw [← map_mul,div_mul_cancel₀ _ nl,em]
  have coeff : Nonempty (Coefficients u k) := by
    by_cases ne : u = star u
    · exact ⟨1,0,0,1,by simpa using ne,by simp,by simp,by simpa using ne,
        by simp,by simp,by simp⟩
    exact coefficients norms hd ne nk
  obtain ⟨w,hw⟩ := reverse_pair B nk nl el.symm eq ef one a b coeff
  have h := congrArg χ hw
  rw [map_mul,map_mul,mul_right_comm,map_mul,← pow_two] at h
  exact mul_right_cancel (h.trans (one_mul _).symm)

variable [FiniteDimensional D V] (an : ∀ x : V, x ≠ 0 → H.h x x ≠ 0)
    (dim : 2 < finrank D V)

include norms hd an dim in
theorem fourth (ne : e ≠ 0) (one : u * star u = 1) {g : H.group} (a : Turn H e u g) :
    χ g ^ 4 = 1 := by
  obtain ⟨y,ny,ye,_⟩ := H.extra_vector e (m := 0) Fin.elim0 (by omega)
  obtain ⟨z,nz,ze,zy⟩ := H.extra_vector e (m := 1) (fun _ => y) dim
  have lift (v : V) (nv : v ≠ 0) : ∃ r, Turn H v u r := by
    obtain ⟨l,el⟩ := B.fixed (H.symm v v).symm
    have nl : l ≠ 0 := (map_ne_zero (ι)).mp (el.symm ▸ an v nv)
    exact turn_exists B nl el.symm one
  obtain ⟨r,b⟩ := lift y ny
  obtain ⟨s,c⟩ := lift z nz
  exact triple (pair_square norms hd χ (an _ ne) (an _ ny) (reverse_zero ye) one a b)
    (pair_square norms hd χ (an _ ne) (an _ nz) (reverse_zero ze) one a c)
    (pair_square norms hd χ (an _ ny) (an _ nz) (reverse_zero (zy 0)) one b c)

include norms hd an dim in
theorem step_fourth (w : V) (a c : D) (h : H.Parameter w a c) :
    χ h.element ^ 4 = 1 := by
  by_cases nz : w = 0
  · have id : h.element = 1 := by
      apply Subtype.ext
      apply LinearEquiv.ext
      intro x
      rw [h.apply,nz,smul_zero,sub_zero]
      rfl
    rw [id,map_one,one_pow]
  let t := 1 - H.h w w * c
  have axis : h.element.val w = t • w := by rw [h.apply]; simp [t,sub_smul]
  have one : t * star t = 1 := by
    have eq := h.element.property w w
    obtain ⟨b,hb⟩ := B.fixed (H.symm w w).symm
    have nb : ι b ≠ 0 := hb.symm ▸ an w nz
    rw [axis,H.mul,H.mul_right,← hb,Algebra.commutes b,← mul_assoc] at eq
    exact mul_right_cancel₀ nb (eq.trans (one_mul _).symm)
  exact fourth norms hd χ an dim nz one ⟨axis,fun x hx => by
    rw [h.apply,hx,zero_mul,zero_smul,sub_zero]⟩

variable {I : Type} [Fintype I] [DecidableEq I] {d : I → Fˣ}

include norms hd in
theorem exponent_four (anis : ∀ x, x ≠ 0 → (B.hermitian d).h x x ≠ 0)
    (size : 2 < Fintype.card I) (f : (B.hermitian d).group →* A) (g : (B.hermitian d).group) :
    f g ^ 4 = 1 := by
  let P := (powMonoidHom (α := A) 4).comp f
  have steps : HasSteps P.ker := by
    intro w a c h
    exact MonoidHom.mem_ker.mpr (step_fourth norms hd f anis (by simpa using size) w a c h)
  exact MonoidHom.mem_ker.mp (show g ∈ P.ker by rw [steps.full]; trivial)

end
end ACSP.Hermitian.Reversal
