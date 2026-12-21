import ACSP.SmoothCharacterTwist
import ACSP.CentralClassTwist
import ACSP.AdmissibleDensity

/-! # Twisting an automorphic realization by its central character

The pullback along g ↦ g s(g)^n is injective on the representation
even when the central change of variables is not surjective.
-/
namespace ACSP.ClassSet
open Filter Topology Weil Detection Picard Module
open scoped TensorProduct MonoidAlgebra
noncomputable section
variable {A G K X E : Type} [Group A] [Group G] [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup E] [Module K E]
    (v : Factor G A) (π : A →* X ≃ₗ[K] X) (τ : G →* E ≃ₗ[K] E)
variable [TopologicalSpace A] (s : A →* A) (χ : A →* Kˣ)
    (z : ∀ g a, Commute (s g) a) (ct : Continuous s)
    (central : ∀ g x, π (s g) x = (χ g).val • x)

include z ct in
theorem smooth_central_character [IsAlgClosed K] [Nontrivial X] [IsTopologicalGroup A]
    [LocallyCompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    (sn : Smooth π) (adm : Admissible π) (ir : ∀ W, Stable π W → W ≠ ⊥ → W = ⊤) :
    ∃ ω : A →* Kˣ, IsLocallyConstant ω ∧ ∀ u y, π (s u) y = (ω u).val • y := by
  obtain ⟨y,ny⟩ := exists_ne (0 : X)
  have near : ∀ᶠ g in 𝓝 (1 : A), π g y = y := by
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (sn y) 1] with g hg
    exact hg.trans (by simp)
  obtain ⟨U,cp,fix⟩ := compact_level near
  have := adm U cp
  have ex : ∃ z ∈ fixedSpace π U.toSubgroup, z ≠ 0 := ⟨y,fun _ h => fix h,ny⟩
  have each (u : A) : ∃ a : Kˣ, ∀ z, π (s u) z = a.val • z := by
    obtain ⟨a,h⟩ := local_schur π ir ex (π (s u)).toLinearMap (fun g x => by
      change π g (π (s u) x) = π (s u) (π g x)
      rw [← LinearEquiv.mul_apply,← LinearEquiv.mul_apply,← map_mul,← map_mul,
        (z u g).eq])
    have nz : a ≠ 0 := by
      intro z
      apply ny
      apply (π (s u)).injective
      exact (h y).trans (by rw [z,zero_smul,map_zero])
    exact ⟨Units.mk0 a nz,h⟩
  choose c hc using each
  let ω : A →* Kˣ := {
    toFun := c
    map_one' := Units.ext (smul_left_injective K ny (by
      dsimp only
      rw [← hc,map_one,map_one,Units.val_one,one_smul]; rfl))
    map_mul' := fun u v => Units.ext (smul_left_injective K ny (by
      dsimp only
      rw [← hc,map_mul,map_mul,LinearEquiv.mul_apply,hc u,hc v,Units.val_mul,mul_smul])) }
  refine ⟨ω,?_,hc⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro u
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
    ((sn y).comp_continuous ct) u] with v hv
  exact Units.ext (smul_left_injective K ny ((hc v y).symm.trans (hv.trans (hc u y))))


variable {Γ : Subgroup A} {e : K ≃+* ℂ} (M : Realization Γ π e)
    (rat : ∀ g ∈ Γ, s g ∈ Γ)

omit [TopologicalSpace A] in
include central in
theorem central_twist_apply (n : ℕ) (a : A) (x : X) :
    π (CentralTwist.twistMap z n a) x = twistBy π (χ^n) a x := by
  change π (a * s a ^ n) x = _
  rw [← map_pow s,map_mul,LinearEquiv.mul_apply,central,map_smul,map_pow,twistBy_apply,
    MonoidHom.pow_apply]

def Realization.centralTwist (M : Realization Γ π e) (z : ∀ g a, Commute (s g) a)
    (central : ∀ g x, π (s g) x = (χ g).val • x) (rat : ∀ g ∈ Γ, s g ∈ Γ)
    (lc : IsLocallyConstant χ) (sm : Smooth π) (n : ℕ) :
    Realization Γ (twistBy π (χ^n)) e := by
  let t := CentralTwist.twistMap z n
  let F : X →ₛₗ[e.toRingHom] (A → ℂ) := {
    toFun x a := M.forms x (t a)
    map_add' := by intro x y; funext a; rw [map_add]; rfl
    map_smul' := by intro c y; funext a; rw [map_smulₛₗ]; rfl }
  have right (g : A) (x : X) (a : A) : F (twistBy π (χ^n) g x) a = F x (a*g) := by
    change M.forms _ (t a) = M.forms _ (t (a*g))
    rw [← central_twist_apply π s χ z central,M.right,map_mul]
  refine ⟨F,?_,?_,right,?_,fun x => (M.finite x).subset (Set.range_comp_subset_range t (M.forms x))⟩
  · intro x y eq
    apply M.inj
    funext a
    have h := congrFun eq a
    change M.forms x (a * s a ^ n) = M.forms y (a * s a ^ n) at h
    rw [← map_pow s,← M.right,← M.right,central,central,map_smulₛₗ,map_smulₛₗ,
      Pi.smul_apply,Pi.smul_apply] at h
    exact smul_right_injective ℂ ((map_ne_zero e).mpr (χ (a^n)).ne_zero) h
  · intro g hg x a
    change M.forms x (t (g*a)) = M.forms x (t a)
    rw [map_mul]
    exact M.left _ (Γ.mul_mem hg (Γ.pow_mem (rat g hg) n)) _ _
  intro x
  have lc' : IsLocallyConstant ⇑(χ^n) := lc.comp (fun c => c^n)
  have eq : (fun g => regular A ℂ g (F x)) = fun g => F (twistBy π (χ^n) g x) :=
    funext fun g => funext fun a => (right g x a).symm
  rw [eq]
  exact (twistBy_smooth π _ lc' sm x).comp F

end
end ACSP.ClassSet
