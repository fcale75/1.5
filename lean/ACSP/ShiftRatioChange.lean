import ACSP.ShiftSquarePaste

namespace ACSP.Inversion.ProjectivePair.Cech.FirstSpace.Map
open AlgebraicGeometry CategoryTheory Scheme.Modules BundleChain
noncomputable section
set_option maxHeartbeats 2100000
variable {k : Type} [Field k] {C D E : FirstSpace k}
    {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    {P : Coefficients C A} {Q : Coefficients D B}

variable {r s : Map C C} {v w : Map D D} {u : Map C D}

theorem ratio_change (i : A →ₐ[k] B) (hu : u.overRing P Q i)
    (j : (pullback u.f).obj C.L ≅ D.L) (hj : u.lift = alongSection j)
    (hr : square r u u v) (hs : square s u u w)
    {e : r.f ≫ s.f = s.f ≫ r.f} {z : Aˣ} (hz : r.HasRatio P s e z)
    (d : v.f ≫ w.f = w.f ≫ v.f) :
    v.HasRatio Q w d (Units.map i.toMonoidHom z) := by
  have h : u.f ≫ (s.f ≫ r.f) = (w.f ≫ v.f) ≫ u.f := by
    rw [← Category.assoc,hs.choose,Category.assoc,hr.choose,Category.assoc]
  unfold HasRatio at *
  apply cancel_along j (rfl : (w.f ≫ v.f) ≫ u.f = (w.f ≫ v.f) ≫ u.f)
  rw [← hj,← paste_over hs hr e d h,hz,pre_chain,
    paste_over hr hs rfl rfl h,← pre_chain,u.commute P Q i hu,mid_chain]
  rfl

theorem extend_square {x : Map E E} {t : Map D E} {m : Map C E}
    (tri : composite u t m) (hr : square r u u v) (hv : square v t t x) :
    square r m m x := by
  obtain ⟨a,ha⟩ := tri
  obtain ⟨b,hb⟩ := hr
  obtain ⟨c,hc⟩ := hv
  have d : m.f ≫ r.f = x.f ≫ m.f := by
    rw [← a,Category.assoc,b,← Category.assoc,c,Category.assoc]
  have l : t.f ≫ v.f ≫ u.f = x.f ≫ m.f := by
    rw [← Category.assoc,c,Category.assoc,a]
  have n : (x.f ≫ t.f) ≫ u.f = x.f ≫ m.f := by rw [Category.assoc,a]
  refine ⟨d,?_⟩
  unfold above at *
  change chain a u.lift t.lift = m.lift at ha
  change chain b r.lift u.lift = chain rfl u.lift v.lift at hb
  change chain c v.lift t.lift = chain rfl t.lift x.lift at hc
  change chain d r.lift m.lift = chain rfl m.lift x.lift
  rw [← ha,← chain_assoc b a l d,hb,chain_assoc rfl c l n,hc,← chain_assoc a rfl rfl n]

end
end ACSP.Inversion.ProjectivePair.Cech.FirstSpace.Map
