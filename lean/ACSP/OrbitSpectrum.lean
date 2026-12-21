import ACSP.ProductSpectrum

/-!
# The full span of the translates at an inert place

An equivariant functional on the span extends linearly to all
functions. Its extension still transforms as required on each
translate of the product, which is all the compact test needs.
-/
namespace ACSP.Balls
open Sp.Line ClassSet Frequency Multiplicative
noncomputable section
variable {P T k : Type} [Field P] [Group T] [Field k] {i : SL P →* T}
    {ψ : P → kˣ} {O : Subring P} {z : T → k}

def unipotent (P : Type) [Field P] : Multiplicative P →* SL P where
  toFun r := n r.toAdd
  map_one' := by
    apply Subtype.ext
    change !![1,(0:P);0,1] = 1
    rw [Matrix.one_fin_two]
  map_mul' := by
    intro a b
    apply Subtype.ext
    change (n (a.toAdd+b.toAdd)).val = (n a.toAdd).val * (n b.toAdd).val
    simp [n,add_comm]

def localSpan (i : SL P →* T) (z : T → k) := orbit (action k i) z

theorem local_stable (i : SL P →* T) (z : T → k) :
    Weil.Stable (action k i) (localSpan i z) := by
  intro g
  change localSpan i z ≤ (localSpan i z).comap (action k i g).toLinearMap
  apply Submodule.span_le.mpr
  rintro _ ⟨h,rfl⟩
  exact Submodule.subset_span ⟨g*h,by
    change action k i (g*h) z = action k i g (action k i h z)
    rw [map_mul,LinearEquiv.mul_apply]⟩

def upperAction (i : SL P →* T) (z : T → k) :
    Multiplicative P →* (localSpan i z) ≃ₗ[k] (localSpan i z) :=
  (Shear.restrict (action k i) (localSpan i z) (local_stable i z)).comp (unipotent P)

theorem EvenSpectrum.occurs (spec : EvenSpectrum i ψ O z) {l : P}
    (χ : Multiplicative P →* kˣ) (char : ∀ r : P, χ (ofAdd r) = ψ (r*l))
    {x : localSpan i z} (occ : Occurs (upperAction i z) χ x) : EvenVal O l := by
  obtain ⟨f,nz,eq⟩ := (functional _ _ _).mp occ
  obtain ⟨L,ext⟩ := f.exists_extend
  have det : ∃ g, L (right k (i g) z) ≠ 0 := by
    by_contra! h
    have ker : localSpan i z ≤ L.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g,rfl⟩
      exact h g
    exact nz ((DFunLike.congr_fun ext x).symm.trans (ker x.property))
  obtain ⟨g,hg⟩ := det
  refine spec L l ?_ g hg
  intro r a
  let y : localSpan i z := ⟨action k i a z,Submodule.subset_span ⟨a,rfl⟩⟩
  have e := eq (ofAdd r) y
  rw [char,← ext] at e
  have move : action k i (n r*a) z = action k i (n r) (action k i a z) := by
    rw [map_mul,LinearEquiv.mul_apply]
  change L (action k i (n r*a) z) = _
  rw [move]
  exact e

end
end ACSP.Balls
