import ACSP.OddDenominators
import ACSP.OddDeckDescent

/-!
# The translation point and its behaviour under pullback

X is the group of geometric points. At level j the point group
under the theta extension identifies with X[j²]. A vector m in
j⁻¹Λ gives the point represented by m/j.
-/
namespace ACSP.Inversion
open Sp
noncomputable section

variable {k Z X : Type} [Field k] [AddCommGroup Z] [Module k Z] [AddCommGroup X]

structure OddTorsion (D : OddLevel k Z) (X : Type) [AddCommGroup X] (j : OddIndex) where
  label : Additive D.K →+ X
  inj : Function.Injective label
  killed : ∀ x, j.n^2 • label x = 0
  onto : ∀ x : X, j.n^2 • x = 0 → ∃ y, label y = x

namespace OddTorsion
variable {I P : Type} [Field P] [CharZero P] {O : Subring P}
    {j : OddIndex} {D : OddLevel k Z} (T : OddTorsion D X j)
    (q : Vec I P →+ X) (van : ∀ x ∈ Parameter.lattice O, q x = 0)

include T in
theorem exponent (x : D.K) : x^(j.n^2) = 1 := by
  apply Additive.ofMul.injective
  apply T.inj
  rw [ofMul_pow,map_nsmul,T.killed]
  exact (map_zero T.label).symm

include van in
theorem exists_point (m : j.domain O (I := I)) : ∃ x, T.label x = q (j.rep m.val) :=
  T.onto _ (by rw [← map_nsmul]; exact van _ (j.square m.property))

def point : j.domain O (I := I) →+ Additive D.K where
  toFun m := (T.exists_point q van m).choose
  map_zero' := by
    apply T.inj
    rw [(T.exists_point q van 0).choose_spec,AddSubgroup.coe_zero,map_zero,map_zero,map_zero]
  map_add' x y := by
    apply T.inj
    rw [(T.exists_point q van (x+y)).choose_spec,map_add T.label,
      (T.exists_point q van x).choose_spec,(T.exists_point q van y).choose_spec,
      AddSubgroup.coe_add,map_add,map_add]

theorem label_point (m : j.domain O (I := I)) :
    T.label (T.point q van m) = q (j.rep m.val) :=
  (T.exists_point q van m).choose_spec

theorem point_one {D : OddLevel k Z} (T : OddTorsion D X 1)
    (m : (1 : OddIndex).domain O (I := I)) : T.point q van m = 0 := by
  apply T.inj
  have h := T.killed (T.point q van m)
  simpa only [OddIndex.n_one,one_pow,one_smul,map_zero] using h

theorem integral (m : j.domain O (I := I)) (h : m.val ∈ Parameter.lattice O) :
    j.n • T.label (T.point q van m) = 0 := by
  rw [T.label_point, ← map_nsmul, OddIndex.recover]
  exact van _ h

theorem transition (a : OddIndex) {D' : OddLevel k Z} (T' : OddTorsion D' X (a*j))
    (m : j.domain O (I := I)) :
    a.n • T'.label (T'.point q van ⟨m.val,OddIndex.grow (a.divides j) O m.property⟩)
      = T.label (T.point q van m) := by
  rw [T'.label_point,T.label_point, ← map_nsmul,OddIndex.transport]

end OddTorsion
end
end ACSP.Inversion
