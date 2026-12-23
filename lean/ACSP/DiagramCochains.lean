import ACSP.DiagramSimplex

namespace ACSP.Polarization.Finiteness
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
variable {ι : Type} [DecidableEq ι]
namespace Diagram

variable (M : Finset ι → Submodule k V) (N : Finset ι → Submodule k W)

def cochains (n : ℕ) : Submodule k (Finset ι → V) where
  carrier := {x | (∀ J, x J ∈ M J) ∧ ∀ J, x J ≠ 0 → J.Nonempty ∧ J.card = n}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
    refine ⟨fun J => (M J).add_mem (hx J) (hy J),fun J h => ?_⟩
    by_cases a : x J = 0
    · exact ey J (by simpa [a] using h)
    · exact ex J a
  smul_mem' := by
    rintro c x ⟨hx,ex⟩
    exact ⟨fun J => (M J).smul_mem c (hx J),fun J h => ex J (fun a => h (by simp [a]))⟩

def cycles (n : ℕ) := cochains M (n+1) ⊓ LinearMap.ker (diff (k := k))

def boundaries (n : ℕ) := (cochains M n).map (diff (k := k))

def small (n : ℕ) := FiniteModulo (cycles M n) (boundaries M n)

def fiber (f : V →ₗ[k] W) (J : Finset ι) : Submodule k V := M J ⊓ LinearMap.ker f

omit [DecidableEq ι] in
theorem fiber_cochains (f : V →ₗ[k] W) (n : ℕ) :
    cochains (fiber M f) n = cochains M n ⊓ LinearMap.ker (act f) := by
  ext x
  constructor
  · rintro ⟨h,e⟩
    exact ⟨⟨fun J => (h J).1,e⟩,show act f x = 0 from funext fun J => (h J).2⟩
  · rintro ⟨⟨h,e⟩,a⟩
    exact ⟨fun J => ⟨h J,show f (x J) = 0 from congrFun (show act f x = 0 from a) J⟩,e⟩

omit [DecidableEq ι] in
theorem cochain_map (f : V →ₗ[k] W) (sur : ∀ J, J.Nonempty → (M J).map f = N J) (n : ℕ) :
    (cochains M n).map (act f) = cochains N n := by
  ext y
  constructor
  · rintro ⟨x,⟨h,e⟩,rfl⟩
    refine ⟨fun J => ?_,fun J hy => e J (fun a => hy (by change f (x J) = 0; simp [a]))⟩
    change f (x J) ∈ N J
    by_cases a : x J = 0
    · simp [a]
    rw [← sur J (e J a).1]
    exact ⟨x J,h J,rfl⟩
  · rintro ⟨h,e⟩
    have aux (J : Finset ι) : ∃ z ∈ M J, f z = y J ∧ (z ≠ 0 → y J ≠ 0) := by
      by_cases a : y J = 0
      · exact ⟨0,(M J).zero_mem,by simp [a]⟩
      have m := h J
      rw [← sur J (e J a).1] at m
      obtain ⟨z,hz,eq⟩ := m
      exact ⟨z,hz,eq,fun _ => a⟩
    choose x hx a b using aux
    exact ⟨x,⟨hx,fun J h' => e J (b J h')⟩,funext a⟩

end Diagram
end
end ACSP.Polarization.Finiteness
