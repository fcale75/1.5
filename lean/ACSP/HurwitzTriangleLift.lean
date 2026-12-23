import ACSP.HurwitzEdgeLabels

/-!
# A single triangle relation suffices

The three factors in a triangle telescope. The remaining term is the
cube of the triangle word, compared with its value in the stabilizer.
A tetrahedron with three such faces supplies its fourth face.
-/
namespace ACSP.Hurwitz.Complex
noncomputable section
variable {V G P : Type} [Group P] [Group G]

namespace Frames
variable {U : V → V → Prop} (X : Frames G P V U)

def offset (g : G) := X.change (X.rep (X.o g)) g

theorem offset_mul (g t : G) (ht : X.o t = X.o 1) :
    X.offset (g*t) = X.offset g * X.lift t := by
  have h := X.fixes g t ht
  rw [offset,offset,h,← X.chain _ g _ (X.represents _) h.symm]
  simp only [change,inv_mul_cancel_left]

theorem edge_formula (g : G) : X.label (X.o g) (X.o (g * X.w)) =
    X.offset g * X.W * (X.offset (g*X.w))⁻¹ := by
  rw [X.evaluate,offset,offset,X.reverse (g*X.w) _ (X.represents _).symm]

def B (t : G) := X.w*t

def Orbit (t : G) (p q r : V) : Prop :=
  ∃ g : G, X.o g = p ∧ X.o (g * X.B t) = q ∧ X.o (g * X.B t * X.B t) = r

def Face (t : G) (p q r : V) := X.Orbit t p q r ∨ X.Orbit t p r q

structure Triangles (t : G) : Prop where
  fixed : X.o t = X.o 1
  closes : X.o (X.B t ^ 3) = X.o 1
  relation : (X.W * X.lift t) ^ 3 = X.lift (X.B t ^ 3)
  covers : ∀ p q r, U p q → U q r → U p r →
    X.Face t p q r ∨ ∃ v, X.Face t p q v ∧ X.Face t q r v ∧ X.Face t p r v

variable {t : G} (h : X.Triangles t)
include h

theorem next (g : G) : X.o (g * X.B t) = X.o (g * X.w) := by
  rw [B,← mul_assoc,X.fixes _ t h.fixed]

theorem side (g : G) : X.label (X.o g) (X.o (g * X.B t)) =
    X.offset g * (X.W * X.lift t) * (X.offset (g * X.B t))⁻¹ := by
  rw [X.next h,X.edge_formula,B,← mul_assoc g,X.offset_mul _ t h.fixed]
  group

theorem closes_at (g : G) :
    X.o (g * X.B t * X.B t * X.B t) = X.o g := by
  rw [show g * X.B t * X.B t * X.B t = g * X.B t ^ 3 by
    simp only [pow_succ,pow_zero,one_mul,mul_assoc],X.fixes _ _ h.closes]

theorem cycle (p q r : V) (e : X.Orbit t p q r) :
    X.label p q * X.label q r * X.label r p = 1 := by
  obtain ⟨g,rfl,rfl,rfl⟩ := e
  have last := X.side h (g * X.B t * X.B t)
  rw [X.closes_at h,show g * X.B t * X.B t * X.B t = g * X.B t ^ 3 by
    simp only [pow_succ,pow_zero,one_mul,mul_assoc],X.offset_mul _ _ h.closes] at last
  rw [last,X.side h g,X.side h (g * X.B t),← h.relation,pow_succ,sq]
  group

theorem face (p q r : V) (e : X.Face t p q r) :
    X.label p q * X.label q r = X.label p r := by
  have sides : ∀ a b c, X.Orbit t a b c → U a b ∧ U b c ∧ U c a := by
    rintro a b c ⟨g,rfl,rfl,rfl⟩
    have a1 (k : G) : U (X.o k) (X.o (k * X.B t)) := by rw [X.next h]; exact X.unit_edge k
    have a3 := a1 (g * X.B t * X.B t)
    rw [X.closes_at h] at a3
    exact ⟨a1 _,a1 _,a3⟩
  rcases e with e | e
  · exact (mul_eq_one_iff_eq_inv.mp (X.cycle h _ _ _ e)).trans
      (X.backwards _ _ (sides _ _ _ e).2.2).symm
  · have eq := X.cycle h _ _ _ e
    obtain ⟨_,rq,qp⟩ := sides _ _ _ e
    rw [X.backwards q p qp,X.backwards r q rq]
    rw [mul_assoc] at eq
    rw [← mul_inv_rev,mul_eq_one_iff_eq_inv.mp eq]

theorem flat : Flat U X.label := by
  refine ⟨X.backwards,?_⟩
  intro p q r pq qr pr
  rcases h.covers p q r pq qr pr with e | ⟨v,pv,qv,rv⟩
  · exact X.face h _ _ _ e
  apply mul_right_cancel (b := X.label r v)
  rw [mul_assoc,X.face h _ _ _ qv,X.face h _ _ _ pv,X.face h _ _ _ rv]

end Frames

end
end ACSP.Hurwitz.Complex
