import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

/-!
# Evaluation of a fixed class

The middle space is H¹ of the bundle tensored with the ideal of the
origin. Keeping track of a single lift makes the pullback formula
apply to isogenies and to inclusions of factors alike.
-/
namespace ACSP.Inversion
noncomputable section
variable {k M Z M' Z' : Type} [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup Z] [Module k Z] [AddCommGroup M'] [Module k M']
    [AddCommGroup Z'] [Module k Z']

structure Evaluation (k M Z : Type) [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup Z] [Module k Z] where
  ι : k →ₗ[k] M
  π : M →ₗ[k] Z
  inj : Function.Injective ι
  surj : Function.Surjective π
  exact : π.ker = ι.range

namespace Evaluation
variable (D : Evaluation k M Z) {s : M →ₗ[k] M} {z : Z} {a : k}

def Value (s : M →ₗ[k] M) (z : Z) (a : k) : Prop :=
  ∃ w, D.π w = z ∧ s w - w = D.ι a

theorem kill (a : k) : D.π (D.ι a) = 0 :=
  LinearMap.mem_ker.mp (D.exact.symm ▸ D.ι.mem_range_self a)

theorem exists_value (fix : ∀ w, D.π w = z → D.π (s w) = z) : ∃ a, D.Value s z a := by
  obtain ⟨w,e⟩ := D.surj z
  have ker : s w - w ∈ D.π.ker := by rw [LinearMap.mem_ker,map_sub,fix w e,e,sub_self]
  rw [D.exact] at ker
  obtain ⟨a,ha⟩ := ker
  exact ⟨a,w,e,ha.symm⟩

variable {D}

theorem Value.lift (v : D.Value s z a) (rigid : ∀ b, s (D.ι b) = D.ι b)
    {w} (e : D.π w = z) : s w - w = D.ι a := by
  obtain ⟨u,h,eq⟩ := v
  have mem : w-u ∈ D.π.ker := by rw [LinearMap.mem_ker,map_sub,h,e,sub_self]
  rw [D.exact] at mem
  obtain ⟨b,hb⟩ := mem
  have same := rigid b
  rw [hb,map_sub] at same
  rw [← eq,sub_eq_iff_eq_add.mp same]
  abel

theorem Value.unique (v : D.Value s z a) (rigid : ∀ b, s (D.ι b) = D.ι b)
    {b} (v' : D.Value s z b) : a = b := by
  obtain ⟨w,e,f⟩ := v'
  exact D.inj ((v.lift rigid e).symm.trans f)

theorem Value.add {y : Z} {b : k} (v : D.Value s z a) (u : D.Value s y b) :
    D.Value s (z+y) (a+b) := by
  obtain ⟨w,rfl,e⟩ := v
  obtain ⟨t,rfl,h⟩ := u
  exact ⟨w+t,map_add _ _ _,by rw [map_add,map_add,← e,← h]; abel⟩

theorem Value.smul (v : D.Value s z a) (c : k) : D.Value s (c • z) (c*a) := by
  obtain ⟨w,rfl,e⟩ := v
  exact ⟨c • w,map_smul _ _ _,by rw [map_smul,← smul_sub,e,← map_smul,smul_eq_mul]⟩

theorem Value.pullback {D' : Evaluation k M' Z'} {t : M' →ₗ[k] M'}
    (v : D.Value s z a) (f : M →ₗ[k] M') (g : Z →ₗ[k] Z')
    (base : ∀ b, f (D.ι b) = D'.ι b) (comm : ∀ w, f (s w) = t (f w))
    (over : ∀ w, D'.π (f w) = g (D.π w)) : D'.Value t (g z) a := by
  obtain ⟨w,rfl,e⟩ := v
  exact ⟨f w,over w,by rw [← comm,← map_sub,e,base]⟩

theorem Value.of_pullback {D' : Evaluation k M' Z'} {t : M' →ₗ[k] M'}
    (f : M →ₗ[k] M') (g : Z →ₗ[k] Z') (base : ∀ b, f (D.ι b) = D'.ι b)
    (comm : ∀ w, f (s w) = t (f w)) (over : ∀ w, D'.π (f w) = g (D.π w))
    (rigid : ∀ b, t (D'.ι b) = D'.ι b)
    (fix : ∀ w, D.π w = z → D.π (s w) = z)
    (v : D'.Value t (g z) a) : D.Value s z a := by
  obtain ⟨b,u⟩ := D.exists_value fix
  have eq := (u.pullback f g base comm over).unique rigid v
  exact eq ▸ u

end Evaluation
end
end ACSP.Inversion
