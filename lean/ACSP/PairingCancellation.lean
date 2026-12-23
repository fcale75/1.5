import ACSP.PairingExchange

namespace ACSP.Inversion.ProjectivePair.Cech.TensorPairing
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
noncomputable section
set_option maxHeartbeats 1800000
variable {X : Scheme.{0}} {M N L M' N' L' M'' N'' L'' : X.Modules}
  {U V : X.Opens}

/-- The three isomorphisms form a commuting diagram with the two multiplications. -/
def Respects (T : TensorPairing M N L) (S : TensorPairing M' N' L')
    (i : M ≅ M') (j : N ≅ N') (k : L ≅ L') : Prop :=
  ∀ (U : X.Opens) (x : Γ(M,U)) (y : Γ(N,U)),
    k.hom.app U (T.mul U x y) = S.mul U (i.hom.app U x) (j.hom.app U y)

variable {T : TensorPairing M N L} {S : TensorPairing M' N' L'}
    {R : TensorPairing M'' N'' L''} {i : M ≅ M'} {j : N ≅ N'} {k : L ≅ L'}

theorem Respects.comp (h : T.Respects S i j k)
    {a : M' ≅ M''} {b : N' ≅ N''} {c : L' ≅ L''} (g : S.Respects R a b c) :
    T.Respects R (i ≪≫ a) (j ≪≫ b) (k ≪≫ c) := by
  intro U x y
  change c.hom.app U (k.hom.app U (T.mul U x y)) = _
  rw [h U,g U]
  rfl

theorem Respects.exchange (h : T.Respects S i j k)
    (l : locallyFreeOne N) (m : locallyFreeOne N') :
    (T.exchange l).Respects (S.exchange m) j i k := fun U x y => h U y x

theorem Respects.unique (h : T.Respects S i j k) {a : M ≅ M'}
    (g : T.Respects S a j k) (line : locallyFreeOne N) : i = a := by
  ext1
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  choose W hw e he using line
  apply LineAtlas.ext (show LineAtlas.Covers W from fun z => ⟨z,hw z⟩)
  intro m V b c
  rw [← naturality,← naturality]
  let y := LocalFrameMap.res N c (e m)
  have ht : LocalFrameMap.FrameOn N V y := PointFrames.frame_restrict (he m) c
  apply (S.frame _ (frame_iso j ht)).injective
  exact (h V _ y).symm.trans (g V _ y)

theorem cancel_second (T : TensorPairing M N L) (S : TensorPairing M' N' L')
    (j : N ≅ N') (k : L ≅ L') (line : locallyFreeOne N) :
    ∃ i, T.Respects S i j k := by
  let t := T.transport (Iso.refl _) (Iso.refl _) k
  let s := S.transport (Iso.refl _) j (Iso.refl _)
  refine ⟨t.cancelRight s line,?_⟩
  intro U x y
  exact (t.cancel_agrees s line x).value t s y

theorem cancel_first (T : TensorPairing M N L) (S : TensorPairing M' N' L')
    (i : M ≅ M') (k : L ≅ L') (l : locallyFreeOne M)
    (m : locallyFreeOne N) (n : locallyFreeOne N') :
    ∃ j, T.Respects S i j k := by
  obtain ⟨j,h⟩ := cancel_second (T.exchange m) (S.exchange n) i k l
  exact ⟨j,fun U x y => h U y x⟩

end
end ACSP.Inversion.ProjectivePair.Cech.TensorPairing
