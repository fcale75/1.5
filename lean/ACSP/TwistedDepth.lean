import ACSP.ClassNeighbors
import ACSP.WeilCore

/-!
# The norm-one restriction of a component of depth zero after twisting

Work in the space of locally constant adelic functions. A classical
form may have several local components. In each irreducible subspace
we only ask for a nonzero vector fixed by the principal subgroup
after some character twist through the norm.
-/
namespace ACSP.ClassSet
open Weil Generation
noncomputable section

variable {A H N K : Type} [Group A] [TopologicalSpace A] [Group H] [CommGroup N] [Field K]
    {j : H →* A} {ν : H →* N} {S : Set H}

def twistedDepth (j : H →* A) (ν : H →* N) (S : Set H) (K : Type) [Field K] :
    Submodule K (A → K) :=
  Submodule.span K {f | ∃ W : Submodule K (A → K), f ∈ W ∧ Stable (action K j) W ∧
    (∀ U ≤ W, Stable (action K j) U → U ≠ ⊥ → U = W) ∧
    ∃ v ∈ W, v ≠ 0 ∧ IsLocallyConstant v ∧ ∃ χ : N →* Kˣ,
      ∀ g ∈ S, (χ (ν g)).val • action K j g v = v}

/-- In the restriction to the norm-one group, all twists disappear.
It suffices to test translates of a single fixed vector per component. -/
theorem twistedDepth_le (L : Submodule K (A → K))
    (test : ∀ v : A → K, IsLocallyConstant v →
      (∀ g ∈ S, ν g = 1 → ∀ a, v (a*j g) = v a) →
        ∀ h, right K (j h) v ∈ L) :
    twistedDepth j ν S K ≤ L := by
  apply Submodule.span_le.mpr
  rintro f ⟨W,hf,stable,irr,v,hv,nz,lc,χ,fixed⟩
  let C := Submodule.span K (Set.range (fun h => action K j h v))
  have sub : C ≤ W := Submodule.span_le.mpr (by
    rintro _ ⟨h,rfl⟩
    exact stable h v hv)
  have ne : C ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨v,Submodule.subset_span ⟨1,by simp⟩,nz⟩
  have eq := irr C sub (orbit_stable (action K j) v) ne
  have inv (g : H) (hg : g ∈ S) (norm : ν g = 1) (a : A) : v (a*j g) = v a := by
    have fix := fixed g hg
    rw [norm,map_one,Units.val_one,one_smul] at fix
    exact congrFun fix a
  have le : C ≤ L := Submodule.span_le.mpr (by
    rintro _ ⟨h,rfl⟩
    exact test v lc inv h)
  exact le (eq.symm ▸ hf : f ∈ C)

end
end ACSP.ClassSet
