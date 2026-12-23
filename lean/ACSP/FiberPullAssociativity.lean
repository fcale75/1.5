import ACSP.PairingAlongIso

namespace ACSP.Inversion.ProjectivePair.Cech.Fiber
open AlgebraicGeometry CategoryTheory Scheme.Modules BundleChain
noncomputable section
set_option maxHeartbeats 2400000
variable {X Y Z T : Scheme.{0}} {L : X.Modules} {M : Y.Modules}
    {N : Z.Modules} {P : T.Modules} {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}
    {x : T ⟶ X} {y : T ⟶ Y} {z : T ⟶ Z}

theorem identify_eq (L : X.Modules) (e : y ≫ f = x) :
    identify L e = (compositePull L e).symm := by
  ext1
  simp [identify,atPoint,compositeIso]

theorem pull_assoc (L : X.Modules) (a : g ≫ f = h) (b : z ≫ g = y) (c : z ≫ h = x)
    (d : y ≫ f = x) :
    compositeIso b (compositePull L a) (compositePull L c) = compositePull L d := by
  have t := identify_comp L a b c d
  rw [identify_eq,identify_eq] at t
  have u := congrArg Iso.hom t
  rw [Iso.trans_hom,Iso.symm_hom,Iso.symm_hom] at u
  rw [atPoint_post]
  ext1
  apply (cancel_epi (compositePull L d).inv).mp
  rw [Iso.trans_hom,← Category.assoc,u,Iso.inv_hom_id,Iso.inv_hom_id]

end
end ACSP.Inversion.ProjectivePair.Cech.Fiber
