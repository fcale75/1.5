import ACSP.AdeleEntries

/-!
# Extending rational coordinate functions to the finite adeles

Each component of the extension depends only on the corresponding
local factor. This allows individual factors to be identified later.
-/
namespace ACSP.Arithmetic.Adelic
open NumberField IsDedekindDomain Module Topology
open scoped NumberField.AdeleRing
noncomputable section
variable {F R : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {δ : R → L.H}

def Scalar {L : LocalGroups (HeightOneSpectrum (𝓞 F))} (δ : R → L.H) (f : R → F) : Prop :=
  ∃ g : L.H → 𝔸ᶠ[F], Continuous g ∧
    (∀ x, g (δ x) = algebraMap F 𝔸ᶠ[F] (f x)) ∧
    ∀ v, ∀ x y : L.H, x v = y v → g x v = g y v

namespace Scalar
variable {f g : R → F}

theorem const (δ : R → L.H) (a : F) : Scalar δ (fun _ => a) :=
  ⟨fun _ => algebraMap F 𝔸ᶠ[F] a,continuous_const,fun _ => rfl,fun _ _ _ _ => rfl⟩

theorem add (h : Scalar δ f) (k : Scalar δ g) : Scalar δ (fun x => f x + g x) := by
  obtain ⟨a,c,d,e⟩ := h
  obtain ⟨b,u,v,w⟩ := k
  refine ⟨fun x => a x + b x,c.add u,fun x => ?_,fun p x y z => ?_⟩
  · simp only [d,v,map_add]
  · exact congrArg₂ (· + ·) (e p x y z) (w p x y z)

theorem mul (h : Scalar δ f) (k : Scalar δ g) : Scalar δ (fun x => f x * g x) := by
  obtain ⟨a,c,d,e⟩ := h
  obtain ⟨b,u,v,w⟩ := k
  refine ⟨fun x => a x * b x,c.mul u,fun x => ?_,fun p x y z => ?_⟩
  · simp only [d,v,map_mul]
  · exact congrArg₂ (· * ·) (e p x y z) (w p x y z)

theorem sum {I : Type} (s : Finset I) {f : I → R → F} (h : ∀ i, Scalar δ (f i)) :
    Scalar δ (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const δ (0:F)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

end Scalar
end
end ACSP.Arithmetic.Adelic
