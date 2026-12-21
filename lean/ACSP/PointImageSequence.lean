import ACSP.PointImageEpi
import ACSP.CechPointSequence

/-! # The kernel sequence for evaluation at a point -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X Z : Scheme.{0}} {z : Z ⟶ X} {f g h : X ⟶ X} {L : X.Modules}
    {N : Z.Modules}

set_option maxHeartbeats 800000

namespace PointImage

open CategoryTheory.Limits

abbrev sequence (b : L ⟶ (pushforward z).obj N) :=
  ShortComplex.mk _ _ (kernel.condition b)

theorem short (b : L ⟶ (pushforward z).obj N) [Epi b] : (sequence b).ShortExact := {
  exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel b) }

variable {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    {s : X ⟶ X} [Subsingleton Z] {o : X}

def point (t : Z) (eq : z t = o) (D : Atlas X s o)
    (b : L ⟶ (pushforward z).obj N) [Epi b]
    (triv : k ≃ₗ[k] Sections p ((pushforward z).obj N) ⊤)
    (van : Subsingleton Γ(L,⊤)) (ac : affineAcyclic (kernel b)) :
    PointSequence p D (sequence b) where
  ex := short b
  vanish := van
  trivialize := triv
  away U h := away t N U (by rw [eq]; exact h)
  unit := by
    have a : region D {o} = D.U o := by
      apply le_antisymm (singleton_le D)
      refine le_iInf fun i => ?_
      rw [Finset.mem_singleton.mp i.property]
    exact onto_affine (short b) ac _ (a.symm ▸ D.affine o) _

end PointImage

end
end ACSP.Inversion.ProjectivePair.Cech

