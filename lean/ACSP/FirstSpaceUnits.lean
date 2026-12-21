import ACSP.FirstSpaceOperators
import ACSP.LineBundleEndomorphisms

/-! # Two isomorphisms out of a line bundle differ by a unit -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules TensorProduct
noncomputable section
variable {k : Type} [Field k] [CharP k 2]
set_option maxHeartbeats 1000000
namespace FirstSpace
variable {D : FirstSpace k} {A : Type} [CommRing A] [Algebra k A]

namespace Coefficients
variable (P : Coefficients D A) (line : LineBundle D.L)
include line
omit [CharP k 2] in
theorem faithful (inj : Function.Injective P.sections) :
    Function.Injective P.multiply := by
  intro a b e
  apply inj
  let W := {U : D.X.Opens // FrameOn D.L U}
  have cov : (⊤ : D.X.Opens) ≤ ⨆ i : W, i.val := by
    intro z _
    obtain ⟨U,h,t⟩ := line z
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨U,t⟩,h⟩
  apply D.X.sheaf.eq_of_locally_eq' (fun i : W => i.val) ⊤ (fun _ => homOfLE le_top) cov
  intro i
  obtain ⟨x,h,_⟩ := i.property
  apply h.1
  change (P.multiply a).app i.val x = (P.multiply b).app i.val x
  rw [e]

omit [CharP k 2] in
theorem represents (surj : Function.Surjective P.sections) (f : D.L ⟶ D.L) :
    ∃ a, P.multiply a = f := by
  obtain ⟨c,hc⟩ := line.scalar f
  obtain ⟨a,rfl⟩ := surj c
  refine ⟨a,?_⟩
  ext U x
  exact (hc U x).symm

omit [CharP k 2] in
theorem ratio (bij : Function.Bijective P.sections) {N : D.X.Modules}
    (f g : D.L ⟶ N) [IsIso f] [IsIso g] : ∃ a : Aˣ, f = P.multiply a.val ≫ g := by
  obtain ⟨a,ha⟩ := P.represents line bij.2 (f ≫ inv g)
  obtain ⟨b,hb⟩ := P.represents line bij.2 (g ≫ inv f)
  have hab : a * b = 1 := by
    apply P.faithful line bij.1
    rw [P.product,ha,hb,Category.assoc,IsIso.inv_hom_id_assoc,IsIso.hom_inv_id]
    ext U x
    rw [app,map_one,one_smul]
    rfl
  refine ⟨⟨a,b,hab,(mul_comm b a).trans hab⟩,?_⟩
  change f = P.multiply a ≫ g
  rw [ha,Category.assoc,IsIso.inv_hom_id,Category.comp_id]

end Coefficients
end FirstSpace
end
end ACSP.Inversion.ProjectivePair.Cech
