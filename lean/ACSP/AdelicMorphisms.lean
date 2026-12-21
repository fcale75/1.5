import ACSP.AdelicScalar

/-!
# Extending a rational homomorphism using adelic coordinates

Closedness of the ambient matrix group keeps the extension in the
group. Density proves the group law, and dependence on a single
local component gives the support assertion.
-/
namespace ACSP.Arithmetic.Adelic
open NumberField IsDedekindDomain Module Topology
open scoped NumberField.AdeleRing
noncomputable section
variable {F R : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {δ : R → L.H}
variable {A I : Type} [Group R] [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    {i : A → I → 𝔸ᶠ[F]} {j : R →* L.H} {e : R →* A}

theorem extend_map (dense : DenseRange j) (cl : IsClosedEmbedding i)
    (coords : ∀ a, ∃ f : R → F, Scalar j f ∧ ∀ x, i (e x) a = algebraMap F 𝔸ᶠ[F] (f x)) :
    ∃ m : L.H →* A, Continuous m ∧ (∀ x, m (j x) = e x) ∧
      ∀ v, ∀ x y : L.H, x v = y v → ∀ a, i (m x) a v = i (m y) a v := by
  have h (a : I) : ∃ g : L.H → 𝔸ᶠ[F], Continuous g ∧
      (∀ x, g (j x) = i (e x) a) ∧ ∀ v, ∀ x y : L.H, x v = y v → g x v = g y v := by
    obtain ⟨f,⟨g,ct,eq,loc⟩,c⟩ := coords a
    exact ⟨g,ct,fun x => (eq x).trans (c x).symm,loc⟩
  choose g ct eq loc using h
  let u (x : L.H) (a : I) := g a x
  have cu : Continuous u := continuous_pi ct
  have rat (x : R) : u (j x) = i (e x) := funext fun a => eq a x
  have hit (x : L.H) : ∃ y, i y = u x :=
    dense.induction_on (p := fun y => u y ∈ Set.range i) x
      (cl.isClosed_range.preimage cu) fun r => ⟨_,(rat r).symm⟩
  choose m hm using hit
  have cm : Continuous m := cl.isInducing.continuous_iff.mpr (cu.congr fun x => (hm x).symm)
  have r (x : R) : m (j x) = e x := cl.injective ((hm _).trans (rat x))
  have mul (x y : L.H) : m (x*y) = m x * m y := by
    refine dense.induction_on₂ (p := fun a b => m (a*b) = m a * m b)
      (isClosed_eq (cm.comp (continuous_fst.mul continuous_snd))
        ((cm.comp continuous_fst).mul (cm.comp continuous_snd))) ?_ x y
    intro a b
    rw [← map_mul,r,r,r,map_mul]
  refine ⟨⟨⟨m,by simpa using r 1⟩,mul⟩,cm,r,?_⟩
  intro v x y he a
  change i (m x) a v = i (m y) a v
  rw [hm,hm]
  exact loc a v x y he

end
end ACSP.Arithmetic.Adelic
