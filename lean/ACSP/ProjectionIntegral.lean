import ACSP.CharacterProjection

/-! # Matrix coefficients of a projection and reversal of products -/
namespace ACSP.Gelfand
open Frequency Wild
noncomputable section
variable {K : Type} [Group K] {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {ρ : K →* Y ≃ₗ[ℂ] Y} {χ : K →* ℂˣ}
variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [TotallyDisconnectedSpace K]

theorem left_shift (A : Average K ℂ) {f : K → ℂ} (lc : IsLocallyConstant f) (g : K) :
    A.integral (fun k => f (g*k)) = A.integral f := by
  have h : Continuous (MulAut.conj g) := by
    change Continuous (fun x => g*x*g⁻¹)
    fun_prop
  have e : (fun k => f (g*k)) = (fun k => (f ∘ MulAut.conj g) (k*g)) := by
    ext k
    simp [MulAut.conj_apply,mul_assoc]
  rw [e,A.right _ (lc.comp_continuous h),A.automorphism orders _ h lc]

variable (P : Projection ρ χ) (sm : ∀ x, IsLocallyConstant (fun g => ρ g x))
    (lc : IsLocallyConstant χ)

omit [IsTopologicalGroup K] [CompactSpace K] [TotallyDisconnectedSpace K] in
include sm lc in
theorem Projection.moment (A : Average K ℂ) (L : Y →ₗ[ℂ] ℂ) (x : Y) :
    A.integral (fun k => L (twist ρ χ k x)) = L (P.op x) := by
  let t : Y →ₗ[ℂ] (K → ℂ) := {
    toFun y k := L (twist ρ χ k y)
    map_add' := fun y z => funext fun k => by simp [twist,smul_add]
    map_smul' := fun c y => funext fun k => by simp [twist]; ring
  }
  let D := A.integral.comp t
  have l : IsLocallyConstant (t x) :=
    (lc.prodMk (sm x)).comp (fun p => L (p.1⁻¹.val • p.2))
  have h := P.preserve x D.ker (fun g => by
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
    have id : t (twist ρ χ g x) = fun k => t x (k*g) :=
      funext fun k => congrArg L (twist_mul ρ χ k g x).symm
    exact (congrArg A.integral id).trans (A.right _ l g))
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero] at h
  have e : t (P.op x) = fun _ => L (P.op x) :=
    funext fun k => congrArg L ((fixed_iff _ _ _).mpr (P.eig x) k)
  exact h.symm.trans ((congrArg A.integral e).trans (A.constant _))

include sm lc in
theorem Projection.reversed (A : Average K ℂ) (j : K → K) (ct : Continuous j)
    (rev : ∀ a b, j (a*b) = j b * j a) (inv : Function.Involutive j)
    (L : Y →ₗ[ℂ] ℂ) (x : Y) :
    A.integral (fun k => L (twist ρ χ (j k) x)) = L (P.op x) := by
  let B : Average K ℂ := {
    integral := A.integral.comp (LinearMap.funLeft ℂ ℂ j)
    one := A.one
    right := by
      intro f l g
      have e : (fun k => f (j k * g)) = fun k => (f ∘ j) (j g * k) := by
        ext k
        simp only [Function.comp_apply,rev,inv g]
      exact (congrArg A.integral e).trans (left_shift A (l.comp_continuous ct) (j g))
  }
  exact P.moment sm lc B L x

include sm lc in
theorem Projection.equiv (g : K) (x : Y) : P.op (ρ g x) = (χ g : ℂ) • P.op x := by
  obtain ⟨A⟩ := exists_average (N := K) (k := ℂ) orders
  have fixed : P.op (twist ρ χ g x) = P.op x := by
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro L
    rw [map_sub,sub_eq_zero,← P.moment sm lc A,← P.moment sm lc A]
    simp_rw [← twist_mul]
    exact A.right (fun k => L (twist ρ χ k x))
      ((lc.prodMk (sm x)).comp (fun p => L (p.1⁻¹.val • p.2))) g
  simpa only [twist,map_smul,← mul_smul,Units.mul_inv,one_smul] using
    congrArg (fun z : Y => (χ g : ℂ) • z) fixed

end
end ACSP.Gelfand
