import ACSP.HeckeMass
import ACSP.SubquotientLift

/-! # Mass is unchanged by translation at a common level -/
namespace ACSP.ClassSet
open Filter Topology Weil Picard DoubleCoset
noncomputable section
variable {A K X : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Field K] [CharZero K] [AddCommGroup X] [Module K X]
    {Γ : Subgroup A} {π : A →* X ≃ₗ[K] X}
local notation "R" => regular A K

def wholePlace (U : OpenSubgroup A) (cp : IsCompact (U : Set A)) (g : A) :
    HeckePlace U.toSubgroup where
  L := A
  v := ⟨MonoidHom.id _,MonoidHom.id _,fun _ => rfl,fun x y hy => by
    change y = 1 at hy
    rw [hy]
    exact Commute.one_right _⟩
  a := g
  level := fun _ h => h
  compact := cp
  op := U.isOpen

def levelMass (Γ : Subgroup A) (U : OpenSubgroup A) [Finite (Classes Γ U.toSubgroup)] :
    (A → K) →ₗ[K] K :=
  let _ : Fintype (Classes Γ U.toSubgroup) := Fintype.ofFinite _
  (mass K Γ U.toSubgroup).comp (LinearMap.funLeft K K (fun c : Classes Γ U.toSubgroup => c.out))

variable (U : OpenSubgroup A) (cp : IsCompact (U : Set A)) [Finite (Classes Γ U.toSubgroup)]
include cp in
theorem levelMass_one : levelMass (K := K) Γ U 1 ≠ 0 := by
  let _ : Fintype (Classes Γ U.toSubgroup) := Fintype.ofFinite _
  exact (wholePlace U cp 1).mass_ne (Γ := Γ) (K := K)

include cp in
theorem levelMass_translate (sq : SquareFactors Γ) (g : A) (f : A → K)
    (left : ∀ γ ∈ Γ, ∀ a, f (γ*a) = f a)
    (fix : ∀ u ∈ U, R u f = f) (both : ∀ u ∈ U, R u (R g f) = R g f) :
    levelMass Γ U (R g f) = levelMass Γ U f := by
  let _ : Fintype (Classes Γ U.toSubgroup) := Fintype.ofFinite _
  let q := wholePlace U cp g
  let a := fun c : Classes Γ U.toSubgroup => f c.out
  let b := fun c : Classes Γ U.toSubgroup => f (c.out*g)
  have e : hecke K Γ U.toSubgroup q.S a = (q.S.card : K) • b := by
    funext c
    change ∑ d ∈ q.S, a (mk Γ U.toSubgroup (c.out*d)) = (q.S.card : K) • b c
    rw [Nat.cast_smul_eq_nsmul K,← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro d hd
    obtain ⟨γ,hγ,w,hw,eq⟩ := mk_out_eq_mul Γ U.toSubgroup (c.out*d)
    obtain ⟨u,hu,v,hv,ed⟩ := mem_doubleCoset.mp (q.inside d hd)
    change d = u * g * v at ed
    unfold a b
    rw [eq,mul_assoc,left γ hγ,show f (c.out*d*w) = f (c.out*d) from congrFun (fix w hw) _,
      ed,← mul_assoc,← mul_assoc,show f (c.out*u*g*v) = f (c.out*u*g) from congrFun (fix v hv) _]
    exact congrFun (both u hu) c.out
  have h := q.mass_hecke sq a
  rw [e,map_smul,smul_eq_mul] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr q.positive.ne') h

end
end ACSP.ClassSet

