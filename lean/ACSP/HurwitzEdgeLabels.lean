import ACSP.HurwitzUnitEdges

/-!
# Lifting the oriented edges

Use representatives in G of the vertices. An edge represented by g
has endpoints o(g) and o(gw). The changes of representatives at its
ends are in the vertex stabilizer. Lift these changes and insert the
involution W between them. The edge stabilizer relation is precisely
what makes the result independent of g.
-/
namespace ACSP.Hurwitz.Complex
noncomputable section
variable {V G P : Type} [Group P] [Group G]

structure Frames (G P V : Type) [Group G] [Group P] (U : V → V → Prop) where
  o : G → V
  onto : Function.Surjective o
  same : ∀ g h, o g = o h ↔ o (g⁻¹ * h) = o 1
  w : G
  invol : w * w = 1
  edges : ∀ p q, U p q ↔ ∃ g, o g = p ∧ o (g*w) = q
  lift : G → P
  product : ∀ a b, o a = o 1 → o b = o 1 → lift (a*b) = lift a * lift b
  W : P
  square : W * W = 1
  stabilizer : ∀ a, o a = o 1 → o (w⁻¹ * a * w) = o 1 →
    lift a * W = W * lift (w⁻¹ * a * w)

namespace Frames
variable {U : V → V → Prop} (X : Frames G P V U)

def rep (p : V) := (X.onto p).choose

theorem represents (p : V) : X.o (X.rep p) = p := (X.onto p).choose_spec

theorem move (g h k : G) (e : X.o h = X.o k) : X.o (g*h) = X.o (g*k) := by
  apply (X.same _ _).mpr
  rw [show (g*h)⁻¹ * (g*k) = h⁻¹*k by group]
  exact (X.same h k).mp e

theorem fixes (g h : G) (e : X.o h = X.o 1) : X.o (g*h) = X.o g := by
  simpa only [mul_one] using X.move g h 1 e

theorem lift_one : X.lift 1 = 1 := by
  have e := X.product 1 1 rfl rfl
  rw [one_mul] at e
  exact mul_left_cancel ((mul_one _).trans e).symm

def change (g h : G) := X.lift (g⁻¹ * h)

theorem refl (g : G) : X.change g g = 1 := by rw [change,inv_mul_cancel,X.lift_one]

theorem chain (g h k : G) (a : X.o g = X.o h) (b : X.o h = X.o k) :
    X.change g h * X.change h k = X.change g k := by
  rw [change,change,change,← X.product _ _ ((X.same _ _).mp a) ((X.same _ _).mp b),
    mul_assoc,mul_inv_cancel_left]

theorem reverse (g h : G) (e : X.o g = X.o h) : X.change g h = (X.change h g)⁻¹ :=
  mul_eq_one_iff_eq_inv.mp ((X.chain g h g e e.symm).trans (X.refl g))

theorem across (g h : G) (a : X.o g = X.o h) (b : X.o (g*X.w) = X.o (h*X.w)) :
    X.change g h * X.W = X.W * X.change (g*X.w) (h*X.w) := by
  have e : (g*X.w)⁻¹ * (h*X.w) = X.w⁻¹ * (g⁻¹*h) * X.w := by group
  rw [change,change,e]
  exact X.stabilizer _ ((X.same _ _).mp a) (e ▸ (X.same _ _).mp b)

def value (p q : V) (g : G) : P :=
  X.change (X.rep p) g * X.W * X.change (g*X.w) (X.rep q)

theorem independent (p q : V) (g h : G)
    (gp : X.o g = p) (gq : X.o (g*X.w) = q)
    (hp : X.o h = p) (hq : X.o (h*X.w) = q) : X.value p q g = X.value p q h := by
  have a := gp.trans hp.symm
  have b := gq.trans hq.symm
  rw [value,value,← X.chain (X.rep p) g h ((X.represents p).trans gp.symm) a,
    mul_assoc _ (X.change g h),X.across _ _ a b]
  simp only [mul_assoc]
  rw [X.chain _ _ _ b (hq.trans (X.represents q).symm)]

def label (p q : V) : P := by
  classical
  exact if e : U p q then X.value p q ((X.edges p q).mp e).choose else 1

theorem unit_edge (g : G) : U (X.o g) (X.o (g*X.w)) :=
  (X.edges _ _).mpr ⟨g,rfl,rfl⟩

theorem evaluate (g : G) : X.label (X.o g) (X.o (g*X.w)) =
    X.change (X.rep (X.o g)) g * X.W * X.change (g*X.w) (X.rep (X.o (g*X.w))) := by
  rw [label,dite_eq_left (X.unit_edge g)]
  have e := ((X.edges _ _).mp (X.unit_edge g)).choose_spec
  exact X.independent _ _ _ g e.1 e.2 rfl rfl

theorem backwards (p q : V) (pq : U p q) : X.label q p = (X.label p q)⁻¹ := by
  obtain ⟨g,rfl,rfl⟩ := (X.edges p q).mp pq
  have e := X.evaluate (g*X.w)
  rw [mul_assoc g X.w X.w,X.invol,mul_one] at e
  rw [e,X.evaluate,X.reverse _ _ (X.represents (X.o (g * X.w))),
    X.reverse g _ (X.represents (X.o g)).symm,mul_inv_rev,mul_inv_rev,
    (mul_eq_one_iff_eq_inv.mp X.square).symm,mul_assoc]

end Frames

end
end ACSP.Hurwitz.Complex
