import ACSP.CubicAffineCoordinates

/-! # The chart at infinity from inversion and translation -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit LocalFrameMap RationalValue
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {X : Scheme.{0}} {U : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)}
    {c : HamiltonCurve.Points k → (Spec (CommRingCat.of k) ⟶ X)}
set_option maxHeartbeats 670000

open scoped Classical
open HamiltonCurve

namespace CubicAffine
def ofRing (A : X.Opens) (aff : IsAffineOpen A) (off : origin (c 0) ∉ A)
    (on : ∀ x y h, origin (c (.some x y h)) ∈ A)
    (r : Pole.R k →+* Γ(X,A)) (s : Function.Surjective r)
    (sc : ∀ b, r (Pole.scalar k b) = scalars p A b)
    (point : ∀ x y h g, value (c (.some x y h)) (on x y h) (r g) = Pole.value h g) :
    CubicAffine p c where
  A := A
  aff := aff
  off := off
  on := on
  xCoord := r (Pole.xx k)
  yCoord := r (Pole.yy k)
  point x y h := ⟨(point x y h _).trans (Pole.value_x h),(point x y h _).trans (Pole.value_y h)⟩
  gen := generate r s sc
  cubic := by simpa only [map_add,map_pow] using congrArg r (Pole.curve_eq k)

omit [CharP k 2] in
theorem pull_gen (H : CubicAffine p c) (f : X ⟶ X) [IsIso f] (over : f ≫ p = p) :
    Subring.closure (insert (f.app H.A H.xCoord)
      (insert (f.app H.A H.yCoord) (Set.range (scalars p (f ⁻¹ᵁ H.A))))) = ⊤ := by
  let S := Subring.closure (insert (f.app H.A H.xCoord)
    (insert (f.app H.A H.yCoord) (Set.range (scalars p (f ⁻¹ᵁ H.A)))))
  have h : ⊤ ≤ S.comap (f.app H.A).hom := by
    rw [← H.gen,Subring.closure_le]
    rintro x (rfl|rfl|⟨a,rfl⟩)
    · exact Subring.subset_closure (by simp)
    · exact Subring.subset_closure (by simp)
    · change f.app H.A (scalars p H.A a) ∈ S
      rw [pull_scalar f over]
      exact Subring.subset_closure (by simp)
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := (ConcreteCategory.bijective_of_isIso (f.app H.A)).2 x
  exact h (show y ∈ (⊤ : Subring Γ(X,H.A)) from trivial)

def charts (H : CubicAffine p c) (f : X ⟶ X) [IsIso f] (over : f ≫ p = p)
    (move : ∀ x, c x ≫ f = c (HamiltonCurve.swap x)) : CubicCharts p c := by
  let W := f ⁻¹ᵁ H.A
  let r := (f.app H.A).hom
  have at_zero : c 0 ≫ f = c (.some 0 0 (finite_zero k)) :=
    (move 0).trans (congrArg c swap_zero)
  have mem : origin (c 0) ∈ W := by
    change origin (c 0 ≫ f) ∈ H.A
    rw [at_zero]
    exact H.on _ _ _
  have val (z : Points k) (hz : origin (c z) ∈ W) (a b : k) (h : (E k).toAffine.Nonsingular a b)
      (eq : c z ≫ f = c (.some a b h)) :
      value (c z) hz (r H.xCoord) = a ∧ value (c z) hz (r H.yCoord) = b :=
    ⟨(pull_value f _ _ eq hz (H.on _ _ _) (H.xCoord)).trans (H.point a b h).1,
      (pull_value f _ _ eq hz (H.on _ _ _) (H.yCoord)).trans (H.point a b h).2⟩
  refine ⟨H.A,H.off,H.on,H.xCoord,H.yCoord,?_,W,
    H.aff.preimage_of_isIso f,mem,r H.xCoord,r H.yCoord,?_,?_,?_,?_,?_⟩
  · exact H.point
  · exact pull_gen H f over
  · rw [mul_add,mul_one,← pow_two,add_comm,← map_pow,← map_add,H.cubic,map_pow]
  · exact (val 0 mem _ _ _ at_zero).1
  · exact (val 0 mem _ _ _ at_zero).2
  · intro x y h hy
    have ne : HamiltonCurve.swap (.some x y h) ≠ 0 := by
      intro e
      change origin (c (.some x y h) ≫ f) ∈ H.A at hy
      rw [move,e] at hy
      exact H.off hy
    obtain ⟨t,w,h',eq,e₁,e₂⟩ := swap_finite h ne
    have e := (move (.some x y h)).trans (congrArg c eq)
    obtain ⟨et,ew⟩ := val _ hy _ _ _ e
    rw [et,ew]
    exact ⟨e₁,e₂⟩

end CubicAffine
end
end ACSP.Inversion.ProjectivePair.Cech
