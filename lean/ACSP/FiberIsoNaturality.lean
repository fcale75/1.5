import ACSP.FiberIsoReindex

namespace ACSP.Inversion.ProjectivePair.Cech.Fiber
open AlgebraicGeometry CategoryTheory Scheme.Modules BundleChain
noncomputable section
set_option maxHeartbeats 2400000
variable {X Y Z T : Scheme.{0}} {L : X.Modules} {M : Y.Modules}
    {N : Z.Modules} {P : T.Modules} {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}
    {x : T ⟶ X} {y : T ⟶ Y} {z : T ⟶ Z}

variable {W : Scheme.{0}} {u : W ⟶ T} {x' : W ⟶ X} {y' : W ⟶ Y} {z' : W ⟶ Z}

variable {S : Scheme.{0}} {O : S.Modules} {p : X ⟶ S} {q : Y ⟶ S} {r : Z ⟶ S}
    {a b : T ⟶ S} {a' b' : W ⟶ S}

theorem reindex_transport (xa : x ≫ p = a) (yb : y ≫ q = b) (fy : y ≫ f = x)
    (xa' : x' ≫ p = a') (yb' : y' ≫ q = b') (fy' : y' ≫ f = x')
    (ea : u ≫ a = a') (eb : u ≫ b = b') (ex : u ≫ x = x') (ey : u ≫ y = y')
    (i : (pullback f).obj ((pullback p).obj O) ≅ (pullback q).obj O) :
    reindex ea eb (transport xa yb fy i) = transport xa' yb' fy' i := by
  unfold transport
  rw [reindex_comp ea ex eb,reindex_comp ex ey eb,reindex_symm,
    reindex_identify O xa xa',reindex_atPoint fy fy',reindex_identify O yb yb']

variable {v : Z ⟶ Z} {t : X ⟶ X} {m : T ⟶ X} {n : T ⟶ Z}

theorem transport_change (e : h ≫ p = r) (d : h ≫ t = v ≫ h)
    (i : (pullback t).obj ((pullback p).obj O) ≅ (pullback p).obj O)
    (j : (pullback v).obj ((pullback r).obj O) ≅ (pullback r).obj O)
    (eq : chain d (alongSection i) (alongSection (compositePull O e)) =
      chain (rfl : v ≫ h = v ≫ h) (alongSection (compositePull O e)) (alongSection j))
    (xa : x ≫ p = a) (mb : m ≫ p = b) (na : n ≫ r = a) (zb : z ≫ r = b)
    (mt : m ≫ t = x) (zh : z ≫ h = m) (nh : n ≫ h = x) (zv : z ≫ v = n) :
    transport xa mb mt i = transport na zb zv j := by
  have k := transport_square d i (compositePull O e) (compositePull O e) j eq
    xa mb zb na mt zh nh zv
  rw [transport_canonical,transport_canonical] at k
  simpa using k

end
end ACSP.Inversion.ProjectivePair.Cech.Fiber
