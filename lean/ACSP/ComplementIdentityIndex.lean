import ACSP.HamiltonGeometric

/-! # The complementary factor uses the index theorem with the identity isogeny -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap Index
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve PicardSystem
noncomputable section
open scoped Classical
variable {k J C : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    [Fintype J] [DecidableEq J] [AddCommGroup C] {m : ℕ} {i : Fin 3 ⊕ Fin m}
    {E Y : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj Y]
    {u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {R : PicardSystem E.left C} {O : OriginClass u R}
    {w : Omega k} {β : J × Complement i → (E ⟶ Y)}
    [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left] [IsCommMonObj Y]
attribute [local instance] EllipticIndex.ringR EllipticIndex.groupPic
  ComplementIndex.groupPic ComplementIndex.ringR
set_option maxHeartbeats 3100000

def EllipticIndex.complement (V : EllipticIndex O w β Y) : ComplementIndex (I := J) i Y where
  R := V.R
  Pic := V.Pic
  ringR := V.ringR
  groupPic := V.groupPic
  incl := V.incl
  data := V.data
  ρ := V.ρ
  inj := V.inj
  compat := V.compat
  system := V.index.power
  mumford := by
    rintro N c ⟨j⟩
    let M := V.index.polarized.cover
    obtain ⟨p,h⟩ := M.polynomial c
    have line : locallyFreeOne N := by
      intro x
      obtain ⟨U,hx,s,fr⟩ := V.index.power.line c x
      exact ⟨U,hx,_,frame_iso j.symm fr⟩
    have up : Nonempty ((Scheme.Modules.pullback (𝟙 Y.left)).obj N ≅ V.index.power.rep c) :=
      ⟨(Scheme.Modules.pullbackId Y.left).app _ ≪≫ j⟩
    exact ⟨p,h,M.index (𝟙 Y) (inferInstanceAs (IsFinite (𝟙 Y.left)))
      (inferInstanceAs (Etale (𝟙 Y.left))) (inferInstanceAs (Surjective (𝟙 Y.left))) N line c up p h⟩

theorem EllipticIndex.complement_entries (V : EllipticIndex O w β Y) :
    ∃ D : ComplementIndex (I := J) i Y, ∀ a, polarMatrix O D.system w β a (D.ρ (D.data.polar a)) :=
  ⟨V.complement,V.entries⟩

end
end ACSP.Inversion.ProjectivePair.Cech
