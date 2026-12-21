import ACSP.MilnorDescent
import ACSP.RealCoverSection

/-! # Real cancellation from topological central covers -/
namespace ACSP.Milnor
noncomputable section
variable {K L : Type} [Field K] [Field L]
open Kernel
variable {R E : Type} [Group R] [Group E] {π : E →* R}
    {Q : RationalCover K π} {σ : K →+* ℝ}

/-- A real specialization of the rational extension. Only the induced
map on central elements is needed to compute real signs. -/
structure RealCoverAt (Q : RationalCover K π) (σ : K →+* ℝ) where
  G : Type
  H : Type
  [gr : Group G]
  [hr : Group H]
  [tg : TopologicalSpace G]
  [th : TopologicalSpace H]
  [cg : IsTopologicalGroup G]
  [ch : IsTopologicalGroup H]
  [sc : SimplyConnectedSpace G]
  [lc : LocallyPathConnectedSpace G]
  p : H →* G
  cover : IsCoveringMap p
  cent : p.ker ≤ Subgroup.center H
  j : E →* H
  k : Multiplicative (KTwo K) →* p.ker
  specialize : ∀ x, j (Q.i x) = (k x).val
  sign : p.ker →* Multiplicative Kernel.Circle
  value : ∀ z : KTwo K, (sign (k (Multiplicative.ofAdd z))).toAdd = realSign σ z

attribute [local instance] RealCoverAt.gr RealCoverAt.hr RealCoverAt.tg RealCoverAt.th
  RealCoverAt.cg RealCoverAt.ch RealCoverAt.sc RealCoverAt.lc

theorem RealCoverAt.character (A : RealCoverAt Q σ) :
    ∃ χ : E →* Multiplicative Kernel.Circle,
      ∀ z : KTwo K, (χ (Q.i (Multiplicative.ofAdd z))).toAdd = realSign σ z := by
  obtain ⟨r,h⟩ := covering_retraction A.p A.cover A.cent
  refine ⟨A.sign.comp (r.comp A.j),fun z => ?_⟩
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,A.specialize,h,A.value]

theorem RationalCover.split_of_covers (Q : RationalCover K π)
    (real : ∀ σ : K →+* ℝ, Nonempty (RealCoverAt Q σ)) : Q.realSplit :=
  fun σ => (real σ).some.character

end
end ACSP.Milnor
