import ACSP.HamiltonDenominators
import ACSP.OddTorsion

/-!
# Constructing the tower from Tate coordinates

For a point labelled by m/j the pullback under [a] uses m/(aj).
Under [a]g⁻¹ it uses gm/(aj). A single odd a works for all places
and all levels.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

namespace HamiltonSplit

variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] {B : QuaternionModel F D} {d : I → Fˣ}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => FiniteIsometries.groups B d

open Inversion

variable {k Z X : Type} [Field k] [AddCommGroup Z] [Module k Z] [AddCommGroup X]
local notation "Λ" => fun v : OddPlace F => Sp.Parameter.lattice (I := I) (ringAt v)

structure TateLevels (F I k Z X : Type) [Field F] [NumberField F] [Field k]
    [AddCommGroup Z] [Module k Z] [AddCommGroup X] where
  q : ∀ v : OddPlace F, Vec I (FieldAt v) →+ X
  van : ∀ v, ∀ m ∈ Sp.Parameter.lattice (ringAt v), q v m = 0
  level : OddIndex → OddLevel k Z
  torsion : ∀ j, OddTorsion (level j) X j
  cover : ∀ z, ∃ j, z ∈ (level j).space
  transfer : ∀ a j : OddIndex, (level j).Pull (level (a*j)) LinearMap.id
  over : ∀ (a j : OddIndex) x y, a.n • (torsion (a*j)).label y = (torsion j).label x →
    (transfer a j).graph.Over x.toMul y.toMul

namespace TateLevels
variable (T : TateLevels F I k Z X)

def point (j : OddIndex) (v : OddPlace F) :=
  (T.torsion j).point (T.q v) (T.van v)

omit [Fintype I] [DecidableEq I] in
theorem transition {j r : OddIndex} (e : j ≤ r) :
    ∃ P : (T.level j).Pull (T.level r) LinearMap.id, ∀ v : OddPlace F,
      ∀ m : j.domain (I := I) (ringAt v), P.graph.Over (T.point j v m).toMul
        (T.point r v ⟨m.val,OddIndex.grow e _ m.property⟩).toMul := by
  obtain ⟨a,rfl⟩ := e
  refine ⟨T.transfer a j, fun v m => ?_⟩
  exact T.over a j _ _ ((T.torsion j).transition (T.q v) (T.van v) a (T.torsion (a*j)) m)

def tower : OddTower k Z OddIndex (fun v : OddPlace F => Vec I (FieldAt v)) where
  level := T.level
  cover := T.cover
  domain j v := j.domain (ringAt v)
  grow e v := OddIndex.grow e (ringAt v)
  exhaust v := v.exhaust
  point := T.point
  transition e := (T.transition e).choose
  over e := (T.transition e).choose_spec

structure Isogeny (T : TateLevels F I k Z X) (S : Choices B d)
    (g : (L).H) (a : OddIndex) (f : Z →ₗ[k] Z) where
  h : X →+ X
  tate : ∀ v m, h (T.q v m) = T.q v (a.n • Sp.act ((S.place v).factor.proj g)⁻¹ m)
  pull : ∀ j, (T.level j).Pull (T.level (a*j)) f
  over : ∀ j x y, h ((T.torsion (a*j)).label y) = (T.torsion j).label x →
    (pull j).graph.Over x.toMul y.toMul

variable {T} {S : Choices B d} {g : (FiniteIsometries.groups B d).H} {a : OddIndex} {f : Z →ₗ[k] Z}

theorem Isogeny.over_point (H : T.Isogeny S g a f) (clear : S.Clears g a)
    (v : OddPlace F) (j : OddIndex) (m : j.domain (ringAt v) (I := I)) :
    ∃ e : Sp.act ((S.place v).factor.proj g) m.val ∈ (a*j).domain (ringAt v),
      (H.pull j).graph.Over (T.point j v m).toMul
        (T.point (a*j) v ⟨Sp.act ((S.place v).factor.proj g) m.val,e⟩).toMul := by
  have hm := S.move_mem clear v (j := j) (x := m.val) m.property
  let y : (a*j).domain (ringAt v) (I := I) := ⟨Sp.act ((S.place v).factor.proj g) m.val,hm⟩
  refine ⟨hm,H.over j (T.point j v m) (T.point (a*j) v y) ?_⟩
  unfold point
  rw [OddTorsion.label_point,OddTorsion.label_point,H.tate]
  exact congrArg (T.q v) (a.move j ((S.place v).factor.proj g) m.val)

theorem Isogeny.pulls (H : T.Isogeny S g a f) (clear : S.Clears g a) (v : OddPlace F) :
    T.tower.Pulls v f (Sp.act ((S.place v).factor.proj g)) :=
  fun j => ⟨a*j,H.pull j,H.over_point clear v j⟩

end TateLevels
end HamiltonSplit
end
end ACSP.Arithmetic
