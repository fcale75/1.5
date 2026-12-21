import ACSP.OddKernelMultiples
import ACSP.OddSymmetricPull

/-! # Restricting the multiplication formula to a subgroup scheme -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
noncomputable section
variable {k : Type} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (p : X ⟶ Y) [IsMonHom p] (i : Y ⟶ X) [IsMonHom i] (split : i ≫ p = 𝟙 Y)
set_option maxHeartbeats 1200000

namespace Projection
local notation "K₀" => equalizer p (1 : X ⟶ Y)

variable {G : Type} [AddCommGroup G] (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (e : AddMonoid.End G) (kill : ∀ x : e.range, u (.ofAdd x.val) ≫ p = 1)
    (proj : ∀ z : G, u (.ofAdd z) ≫ p ≫ i = u (.ofAdd (z - e z)))

open ACSP.Arithmetic.HamiltonSplit LocalFrameMap
variable {L : X.left.Modules} {N : Y.left.Modules} {D₁ : LocalFunctions.FirstBundle k e.range}


variable [IsCommMonObj X] {H : Type} [AddCommGroup H] {E : H → X.left.Modules}
    {a : H} (V : PicardValues (X := X) (E a) H)
    (faithful : ∀ b c, Nonempty (E b ≅ E c) → b = c)
    (values : ∀ f : X ⟶ X, Nonempty ((Scheme.Modules.pullback f.left).obj (E a) ≅ E (V.value f)))
    (symm : Nonempty ((Scheme.Modules.pullback (inverseMap X)).obj (E a) ≅ E a))

include faithful values symm in
theorem kernel_symmetric_pull (n : ℕ) :
    Nonempty ((Scheme.Modules.pullback (multiplyKernel p n).left).obj
      ((Scheme.Modules.pullback (inclusion p).left).obj (E a)) ≅
      (Scheme.Modules.pullback (inclusion p).left).obj (E (n^2 • a))) := by
  have eq := congrArg (fun t : K₀ ⟶ X => t.left) (multiply_inc p n)
  obtain ⟨h⟩ := V.symmetric_pull faithful values symm n
  exact ⟨compositePull (E a) (g := (multiplyKernel p n).left) (f := (inclusion p).left) eq ≪≫
    (compositePull (E a) (g := (inclusion p).left) (f := ((𝟙 X)^n).left) rfl).symm ≪≫
    (Scheme.Modules.pullback (inclusion p).left).mapIso h⟩

end Projection
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
