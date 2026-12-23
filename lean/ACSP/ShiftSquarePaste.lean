import ACSP.CechChainScalars
import ACSP.UniversalKernelPairing

/-! # Compatibility of the commutator scalar with extension of the base -/
namespace ACSP.Inversion.ProjectivePair.Cech.FirstSpace.Map
open AlgebraicGeometry CategoryTheory Scheme.Modules BundleChain
noncomputable section
set_option maxHeartbeats 2100000
variable {k : Type} [Field k] {C D E : FirstSpace k}
    {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    {P : Coefficients C A} {Q : Coefficients D B}

theorem cancel_along {X Y Z : Scheme.{0}} {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}
    {L : X.Modules} {M : Y.Modules} {N : Z.Modules} (i : (pullback f).obj L ≅ M)
    (e : g ≫ f = h) {a b : M ⟶ (pushforward g).obj N}
    (eq : chain e (alongSection i) a = chain e (alongSection i) b) : a = b := by
  apply (cancel_epi i.hom).mp
  apply chain_injective L e N
  change chain e (LocalFrameMap.pull f L) _ = chain e (LocalFrameMap.pull f L) _
  rw [← mid_chain,← mid_chain (u := i.hom) (b := b)]
  exact eq

variable {r s : Map C C} {v w : Map D D} {u : Map C D}

theorem paste_over (hr : square r u u v) (hs : square s u u w)
    {f : C.X ⟶ C.X} {g : D.X ⟶ D.X} (e : s.f ≫ r.f = f) (d : w.f ≫ v.f = g)
    (h : u.f ≫ f = g ≫ u.f) :
    chain h (r.above s e) u.lift =
      chain (rfl : g ≫ u.f = g ≫ u.f) u.lift (v.above w d) := by
  obtain ⟨er,hr⟩ := hr
  obtain ⟨es,hs⟩ := hs
  change chain er r.lift u.lift = chain rfl u.lift v.lift at hr
  change chain es s.lift u.lift = chain rfl u.lift w.lift at hs
  have m : (w.f ≫ u.f) ≫ r.f = g ≫ u.f := by
    rw [Category.assoc,er,← Category.assoc,d]
  have n : w.f ≫ v.f ≫ u.f = g ≫ u.f := by rw [← Category.assoc,d]
  change chain h (chain e r.lift s.lift) u.lift = chain rfl u.lift (chain d v.lift w.lift)
  rw [chain_assoc e es h m,hs,← chain_assoc er rfl n m,hr,chain_assoc rfl d n rfl]

end
end ACSP.Inversion.ProjectivePair.Cech.FirstSpace.Map
