import ACSP.HomogeneousTuples
import ACSP.PicardCoroots

/-! # Genericity in the continuous homogeneous bar resolution

The coefficient field has the discrete topology. In degree zero the
only allowed primitive is zero, as in the unaugmented complex. -/
namespace ACSP.Wild
noncomputable section
variable {W k : Type} [Group W] [TopologicalSpace W] [Field k]

def continuousExact (χ : W →* kˣ) : Prop :=
  ∀ (n : ℕ) (f : (Fin (n+1) → W) → k), IsLocallyConstant f →
    (∀ g x, f (fun i => g * x i) = (χ g : k) * f x) → alternating f = 0 →
    ∃ b : (Fin n → W) → k, IsLocallyConstant b ∧
      (∀ g x, b (fun i => g * x i) = (χ g : k) * b x) ∧
      (n = 0 → b = 0) ∧ alternating b = f

theorem Acyclic.continuous {χ : W →* kˣ} (h : Acyclic χ) : continuousExact χ := by
  intro n f lc eq closed
  have z : d (onLists f) = 0 := by
    funext l
    by_cases len : l.length = n+1+1
    · obtain ⟨x,rfl⟩ := tuple_of_length l len
      rw [d_tuple]
      simpa only [onLists_tuple,Pi.zero_apply] using congrFun closed x
    exact d_other f l len
  obtain ⟨b,sm,act,base,_,db⟩ := h n (onLists f) (onLists_smooth lc)
    (onLists_equivariant eq) (onLists_other f) z
  refine ⟨fun x => b (List.ofFn x),tuples_smooth sm,?_,?_,?_⟩
  · intro g x
    simpa only [List.map_ofFn,Function.comp_def] using act g (List.ofFn x)
  · intro hn
    subst n
    funext x
    simpa using base
  funext x
  rw [← d_tuple,db,onLists_tuple]

end
end ACSP.Wild

namespace ACSP.Picard.Sim
open LocalInertia
noncomputable section
variable {I k : Type} [Field k] [Infinite k] {t : ℕ} [Fact t.Prime]

theorem generic_all_ratios {φ : weil t →* Torus k I}
    (acyc : ∀ α, DualRoot α → Wild.Acyclic (α.comp φ)) :
    ∀ (i : I) (r j : Fin 3), r ≠ j → Wild.continuousExact ((ratio i r j).comp φ) :=
  fun i r j h => (acyc _ (ratio_is_root i r j h)).continuous

end
end ACSP.Picard.Sim
