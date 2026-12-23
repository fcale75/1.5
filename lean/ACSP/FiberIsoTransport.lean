import ACSP.FiberIsoSquare

namespace ACSP.Inversion.ProjectivePair.Cech.Fiber
open AlgebraicGeometry CategoryTheory Scheme.Modules BundleChain
noncomputable section
set_option maxHeartbeats 2400000
variable {X Y Z T : Scheme.{0}} {L : X.Modules} {M : Y.Modules}
    {N : Z.Modules} {P : T.Modules} {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}
    {x : T ⟶ X} {y : T ⟶ Y} {z : T ⟶ Z}

variable {S W : Scheme.{0}} {O : S.Modules}
    {p : X ⟶ S} {q : Y ⟶ S} {r : Z ⟶ S} {s : W ⟶ S}
    {u : W ⟶ X} {v : Z ⟶ W} {w : T ⟶ W} {a b c d : T ⟶ S}

/-- A map of pullbacks of O carries the fiber O(a) to O(b). -/
def transport (xa : x ≫ p = a) (yb : y ≫ q = b) (fy : y ≫ f = x)
    (i : (pullback f).obj ((pullback p).obj O) ≅ (pullback q).obj O) :
    (pullback a).obj O ≅ (pullback b).obj O :=
  identify O xa ≪≫ atPoint fy i ≪≫ (identify O yb).symm

theorem transport_comp (xa : x ≫ p = a) (yb : y ≫ q = b) (zc : z ≫ r = c)
    (fy : y ≫ f = x) (gz : z ≫ g = y)
    (i : (pullback f).obj ((pullback p).obj O) ≅ (pullback q).obj O)
    (j : (pullback g).obj ((pullback q).obj O) ≅ (pullback r).obj O) :
    transport xa yb fy i ≪≫ transport yb zc gz j =
      identify O xa ≪≫ (atPoint fy i ≪≫ atPoint gz j) ≪≫ (identify O zc).symm := by
  ext1
  simp [transport]

theorem transport_square (e : g ≫ f = v ≫ u)
    (i : (pullback f).obj ((pullback p).obj O) ≅ (pullback q).obj O)
    (j : (pullback g).obj ((pullback q).obj O) ≅ (pullback r).obj O)
    (l : (pullback u).obj ((pullback p).obj O) ≅ (pullback s).obj O)
    (m : (pullback v).obj ((pullback s).obj O) ≅ (pullback r).obj O)
    (eq : chain e (alongSection i) (alongSection j) =
      chain (rfl : v ≫ u = v ≫ u) (alongSection l) (alongSection m))
    (xa : x ≫ p = a) (yb : y ≫ q = b) (zc : z ≫ r = c) (wd : w ≫ s = d)
    (fy : y ≫ f = x) (gz : z ≫ g = y) (uw : w ≫ u = x) (vz : z ≫ v = w) :
    transport xa yb fy i ≪≫ transport yb zc gz j =
      transport xa wd uw l ≪≫ transport wd zc vz m := by
  rw [transport_comp,transport_comp,atPoint_square e i j l m eq fy gz uw vz]

theorem transport_canonical (O : S.Modules) (e : f ≫ p = q)
    (xa : x ≫ p = a) (ya : y ≫ q = a) (fy : y ≫ f = x) :
    transport xa ya fy (compositePull O e) = Iso.refl _ := by
  have t := identify_comp O e fy ya xa
  ext1
  change (identify O xa).hom ≫ (atPoint fy (compositePull O e)).hom ≫ (identify O ya).inv = 𝟙 _
  rw [← Category.assoc,← Iso.trans_hom,t,Iso.hom_inv_id]

end
end ACSP.Inversion.ProjectivePair.Cech.Fiber
