import ACSP.ShiftRatioChange

namespace ACSP.Inversion.ProjectivePair.Cech.FirstSpace.Map
open AlgebraicGeometry CategoryTheory Scheme.Modules BundleChain
noncomputable section
set_option maxHeartbeats 2100000
variable {k : Type} [Field k] {C D E : FirstSpace k}
    {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    {P : Coefficients C A} {Q : Coefficients D B}

variable {r : Map C C} {v : Map D D} {u : Map C D}

theorem cancel_square {x : Map E E} {t : Map D E} {m : Map C E}
    (j : (pullback u.f).obj C.L ≅ D.L) (hj : u.lift = alongSection j)
    (tri : composite u t m) (hr : square r u u v) (hx : square r m m x)
    (c : t.f ≫ v.f = x.f ≫ t.f) : square v t t x := by
  obtain ⟨a,ha⟩ := tri
  obtain ⟨b,hb⟩ := hr
  obtain ⟨d,hd⟩ := hx
  have l : t.f ≫ v.f ≫ u.f = x.f ≫ m.f := by
    rw [← Category.assoc,c,Category.assoc,a]
  have n : (x.f ≫ t.f) ≫ u.f = x.f ≫ m.f := by rw [Category.assoc,a]
  change chain a u.lift t.lift = m.lift at ha
  change chain b r.lift u.lift = chain rfl u.lift v.lift at hb
  change chain d r.lift m.lift = chain rfl m.lift x.lift at hd
  rw [← ha,← chain_assoc b a l d,hb,chain_assoc rfl c l n,
    chain_assoc a rfl rfl n,hj] at hd
  exact ⟨c,cancel_along j n hd⟩

theorem cancel_triangle {W : FirstSpace k} {z : Map W C} {t : Map D E} {m : Map C E}
    {l : Map W D} {o : Map W E}
    (j : (pullback z.f).obj W.L ≅ C.L) (hj : z.lift = alongSection j)
    (a : composite z u l) (b : composite l t o) (d : composite z m o)
    (e : t.f ≫ u.f = m.f) : composite u t m := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  obtain ⟨s,hs⟩ := d
  change chain p z.lift u.lift = l.lift at hp
  change chain q l.lift t.lift = o.lift at hq
  change chain s z.lift m.lift = o.lift at hs
  rw [← hp,chain_assoc p e q s,← hs,hj] at hq
  exact ⟨e,cancel_along j s hq⟩

end
end ACSP.Inversion.ProjectivePair.Cech.FirstSpace.Map
