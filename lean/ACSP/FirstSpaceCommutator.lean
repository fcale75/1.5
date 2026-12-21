import ACSP.FirstSpaceUnits

/-! # The commutator scalar is independent of both lifts of commuting automorphisms -/
namespace ACSP.Inversion.ProjectivePair.Cech.FirstSpace
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {C : FirstSpace k} (P : Coefficients C A)
set_option maxHeartbeats 1500000

namespace Map
variable (r s : Map C C)

abbrev rescale (a : Aˣ) : Map C C := ⟨r.f,r.over,P.multiply a.val ≫ r.lift⟩

theorem above_rescale (hr : r.overRing P P (AlgHom.id k A))
    (a b : Aˣ) {f : C.X ⟶ C.X} (e : s.f ≫ r.f = f) :
    (r.rescale P a).above (s.rescale P b) e =
      P.multiply (a*b).val ≫ r.above s e := by
  have h : P.multiply b.val ≫ r.lift = r.lift ≫ (pushforward r.f).map (P.multiply b.val) :=
    r.commute P P _ hr _
  simp only [rescale,above,Functor.map_comp,Units.val_mul,mul_comm a.val b.val,
    P.product,Category.assoc,← Category.assoc r.lift ((pushforward r.f).map (P.multiply b.val)),← h]

def HasRatio (e : r.f ≫ s.f = s.f ≫ r.f) (u : Aˣ) : Prop :=
  s.above r e = P.multiply u.val ≫ r.above s rfl

theorem rescale_ratio (hr : r.overRing P P (AlgHom.id k A))
    (hs : s.overRing P P (AlgHom.id k A))
    (a b : Aˣ) {e : r.f ≫ s.f = s.f ≫ r.f} {u : Aˣ} (h : r.HasRatio P s e u) :
    (r.rescale P a).HasRatio P (s.rescale P b) e u := by
  unfold HasRatio at *
  rw [above_rescale P s r hs b a e, above_rescale P r s hr a b rfl,h,
    ← Category.assoc,← P.product,← Category.assoc,← P.product]
  simp only [Units.val_mul]
  rw [mul_comm b.val a.val,mul_comm u.val]

variable (line : LineBundle C.L) (bij : Function.Bijective P.sections)
include line bij

theorem unique_ratio [IsIso r.lift] [IsIso s.lift]
    (e : r.f ≫ s.f = s.f ≫ r.f) : ∃! u : Aˣ, r.HasRatio P s e u := by
  have : IsIso (s.above r e) := by unfold above; infer_instance
  have : IsIso (r.above s rfl) := by unfold above; infer_instance
  obtain ⟨a,h⟩ := P.ratio line bij (s.above r e) (r.above s rfl)
  refine ⟨a,h,fun b hb => Units.ext (P.faithful line bij.1 ?_)⟩
  exact (cancel_mono (r.above s rfl)).mp (Eq.trans (Eq.symm hb) h)

theorem is_rescale [IsIso r.lift] [IsIso s.lift] (eq : r.f = s.f) :
    ∃ a : Aˣ, s = r.rescale P a := by
  obtain ⟨f,h,t⟩ := r
  obtain ⟨g,l,v⟩ := s
  change f = g at eq
  subst g
  obtain ⟨a,ha⟩ := P.ratio line bij v t
  exact ⟨a,by rw [ha]⟩

end Map
end
end ACSP.Inversion.ProjectivePair.Cech.FirstSpace
