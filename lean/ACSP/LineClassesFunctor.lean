import ACSP.LineClassesOperations

/-! # Constructing the Picard group and its pullbacks from quotient bundles -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {M N L : X.Modules} {U V T : X.Opens}
    {ι : Type} {W : ι → X.Opens}
set_option maxHeartbeats 320000

namespace LineClasses
variable {Y : Scheme.{0}} (q : Quotients X)

@[instance_reducible]
def group (q : Quotients X) : AddCommGroup (Class X) := by
  let _ : Zero (Class X) := ⟨cl (one X)⟩
  let _ : Add (Class X) := ⟨plus q⟩
  let _ : Neg (Class X) := ⟨negative q⟩
  exact {
    zero := cl (one X)
    add := plus q
    neg := negative q
    add_assoc := plus_assoc q
    add_comm := plus_comm q
    add_zero := plus_zero q
    zero_add x := (plus_comm q _ x).trans (plus_zero q x)
    neg_add_cancel := plus_neg q
    nsmul := nsmulRec
    zsmul := zsmulRec }

theorem product_class (A B C : Bundle X) (S : TensorPairing A.obj B.obj C.obj) :
    plus q (cl A) (cl B) = cl C :=
  unique (paired q _ _) ((paired_iff A B C).mpr ⟨S⟩)

def classes (q : Quotients X) : LineClassGroup X where
  A := Class X
  group := group q
  cl L l := cl ⟨L,l⟩
  onto x := ⟨_,(rep x).line,cl_rep x⟩
  iso M N m n := cl_eq ⟨M,m⟩ ⟨N,n⟩
  tensor M N m n := by
    let A : Bundle X := ⟨M,m⟩
    let B : Bundle X := ⟨N,n⟩
    let C := rep (plus q (cl A) (cl B))
    have p : Paired (cl A) (cl B) (cl C) := by
      unfold C
      rw [cl_rep]
      exact paired q _ _
    exact ⟨C.obj,C.line,cl_rep _,(paired_iff A B C).mp p⟩

def pulled (f : Y ⟶ X) (A : Bundle X) : Bundle Y :=
  ⟨(Scheme.Modules.pullback f).obj A.obj,pullback_line_class f A.line⟩

def read (f : Y ⟶ X) (x : Class X) := cl (pulled f (rep x))

theorem read_cl (f : Y ⟶ X) (A : Bundle X) :
    read f (cl A) = cl (pulled f A) :=
  (cl_eq _ _).mpr ⟨(Scheme.Modules.pullback f).mapIso (iso A)⟩

theorem read_add (r : Quotients Y) (f : Y ⟶ X) (x y : Class X) :
    read f (plus q x y) = plus r (read f x) (read f y) :=
  (product_class r (pulled f (rep x)) (pulled f (rep y)) (pulled f (rep (plus q x y)))
    (LineAtlas.pull_pairing f (rep x).line (rep y).line (paired q x y).some).some).symm

attribute [local instance] LineClassGroup.group

def picard (h : ∀ X : Scheme.{0}, Quotients X) : PicardFunctor where
  pic X := classes (h X)
  pull {X Y} f := by
    let _ := group (h X)
    let _ := group (h Y)
    exact (show Class X →+ Class Y from AddMonoidHom.mk' (read f) (read_add (h X) (h Y) f))
  pull_cl f L l := by exact (read_cl f ⟨L,l⟩).symm

end LineClasses
end
end ACSP.Inversion.ProjectivePair.Cech
