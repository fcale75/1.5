import ACSP.LineAtlasAssociative

/-! # Tensor products and duals on the small set of line bundle classes -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {M N L : X.Modules} {U V T : X.Opens}
    {ι : Type} {W : ι → X.Opens}
set_option maxHeartbeats 320000

namespace LineClasses

/-- The only sheaf construction needed is the quotient of two line bundles,
with its evaluation pairing. -/
def Quotients (X : Scheme.{0}) : Prop :=
  ∀ A B : Bundle X, ∃ Q : Bundle X, Nonempty (TensorPairing Q.obj B.obj A.obj)

def one (X : Scheme.{0}) : Bundle X :=
  ⟨functions X,fun _ => ⟨⊤,by trivial,_,functions_frame _⟩⟩

def rep (x : Class X) : Bundle X := (onto X x).choose

theorem cl_rep (x : Class X) : cl (rep x) = x := (onto X x).choose_spec

def iso (A : Bundle X) : (rep (cl A)).obj ≅ A.obj :=
  ((cl_eq _ _).mp (cl_rep (cl A))).some

def Paired (x y z : Class X) : Prop :=
  Nonempty (TensorPairing (rep x).obj (rep y).obj (rep z).obj)

theorem paired_iff (A B C : Bundle X) :
    Paired (cl A) (cl B) (cl C) ↔ Nonempty (TensorPairing A.obj B.obj C.obj) :=
  ⟨fun h => ⟨h.some.transport (iso A).symm (iso B).symm (iso C)⟩,
   fun h => ⟨h.some.transport (iso A) (iso B) (iso C).symm⟩⟩

theorem unique {x y z w : Class X} (h : Paired x y z) (k : Paired x y w) : z = w := by
  have e := (cl_eq (rep z) (rep w)).mpr
    (LineAtlas.product_unique (rep x).line (rep y).line h.some k.some)
  rwa [cl_rep,cl_rep] at e

variable (q : Quotients X)
include q in
theorem has_sum (x y : Class X) : ∃ z, Paired x y z := by
  obtain ⟨P,⟨S⟩⟩ := q (one X) (rep y)
  obtain ⟨Q,⟨R⟩⟩ := q (rep x) P
  refine ⟨cl Q,?_⟩
  have h := (paired_iff (rep x) (rep y) Q).mpr
    (LineAtlas.multiply_of_quotients (rep x).line (rep y).line S R)
  rwa [cl_rep,cl_rep] at h

def plus (q : Quotients X) (x y : Class X) := (has_sum q x y).choose
def negative (q : Quotients X) (x : Class X) := cl (q (one X) (rep x)).choose

theorem paired (x y : Class X) : Paired x y (plus q x y) :=
  (has_sum q x y).choose_spec

theorem plus_comm (x y : Class X) : plus q x y = plus q y x :=
  unique (LineAtlas.swap (rep x).line (rep y).line (paired q x y).some) (paired q y x)

theorem plus_assoc (x y z : Class X) :
    plus q (plus q x y) z = plus q x (plus q y z) := by
  have e := (cl_eq (rep (plus q (plus q x y) z)) (rep (plus q x (plus q y z)))).mpr
    (LineAtlas.associative (rep x).line (rep y).line (rep z).line
      (paired q x y).some (paired q _ z).some (paired q y z).some (paired q x _).some)
  rwa [cl_rep,cl_rep] at e

theorem plus_zero (x : Class X) : plus q x (cl (one X)) = x := by
  have e := (paired_iff (rep x) (one X) (rep x)).mpr (LineAtlas.unit (rep x).line)
  rw [cl_rep] at e
  exact unique (paired q _ _) e

theorem plus_neg (x : Class X) : plus q (negative q x) x = cl (one X) := by
  have e := (paired_iff _ (rep x) (one X)).mpr (q (one X) (rep x)).choose_spec
  rw [cl_rep] at e
  exact unique (paired q _ _) e

end LineClasses
end
end ACSP.Inversion.ProjectivePair.Cech
