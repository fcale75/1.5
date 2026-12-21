import ACSP.IntegralDiagonal
import ACSP.TwoLevelCommutators
import ACSP.PadicCharacter

/-! # Integral copies of SL₂ at two levels sharing a diagonal torus -/
namespace ACSP.Arithmetic.Dihedral
open Topology Levels
open scoped commutatorElement
noncomputable section
variable {S A : Type} [Group S] [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    {δ : S →* A}

open RankOne

variable {p : ℕ} [Fact p.Prime] {P Q : OpenSubgroup A}

structure CommonTorus (p : ℕ) [Fact p.Prime] (P Q : OpenSubgroup A) where
  first : Group₂ ℤ_[p] →* P.toSubgroup
  second : Group₂ ℤ_[p] →* Q.toSubgroup
  agree : ∀ a, (first (torus a)).val = (second (torus a)).val

def reduceUnit (a : ℤ_[p]ˣ) : (ZMod p)ˣ :=
  Units.map (PadicInt.toZMod (p := p)).toMonoidHom a

theorem lift_unit (x : (ZMod p)ˣ) : ∃ a : ℤ_[p]ˣ, reduceUnit a = x := by
  let z : ℤ_[p] := x.val.val
  have e : PadicInt.toZMod z = x.val := by simp [z]
  have unit := Picard.residue_unit z (e.symm ▸ x.ne_zero)
  exact ⟨unit.unit,Units.ext e⟩

theorem torus_mem {H : Type} [Group H] (i : Group₂ ℤ_[p] →* H) (large : 3 < p)
    (a : ℤ_[p]ˣ) : i (torus a) ∈ commutator H := by
  have unit (m : ℕ) (pos : 0 < m) (lt : m < p) : IsUnit (m : ℤ_[p]) := by
    apply Picard.residue_unit
    rw [map_natCast]
    exact fun e => lt.not_ge (Nat.le_of_dvd pos ((CharP.cast_eq_zero_iff (ZMod p) p m).mp e))
  have two : IsUnit (2 : ℤ_[p]) := by simpa using unit 2 (by decide) (by omega)
  have three : IsUnit (3 : ℤ_[p]) := by simpa using unit 3 (by decide) large
  have le : (commutator (Group₂ ℤ_[p])).map i ≤ commutator H := by
    rw [commutator_def,Subgroup.map_commutator,commutator_def]
    exact Subgroup.commutator_mono le_top le_top
  exact le ⟨_,torus_derived two three a,rfl⟩

variable {B : Type} [CommGroup B]

theorem CommonTorus.witness (D : CommonTorus p P Q) (large : 3 < p)
    (d : DenseRange δ) (χ : lattice δ P →* B) (a : ℤ_[p]ˣ)
    (O : Set Q.toSubgroup) (op : IsOpen O) (mem : D.second (torus a) ∈ O)
    (moves : ∀ x : lattice δ Q, x ∈ commutator (lattice δ Q) →
      atLevel δ Q.toSubgroup x ∈ O →
      ∀ hx : x.val ∈ lattice δ P, χ ⟨x.val,hx⟩ ≠ 1)
    (V : Set A) (ov : IsOpen V) (one : 1 ∈ V) :
    ∃ z : lattice δ P, δ z.val ∈ V ∧ χ z ≠ 1 := by
  have hp : (D.second (torus a)).val ∈ P := D.agree a ▸ (D.first (torus a)).property
  have dp : (⟨_,hp⟩ : P.toSubgroup) ∈ commutator P.toSubgroup := by
    rw [show (⟨_,hp⟩ : P.toSubgroup) = D.first (torus a) from Subtype.ext (D.agree a).symm]
    exact torus_mem _ large _
  refine two_level_witness (Q := Q) d hp (D.second (torus a)).property dp
    (torus_mem D.second large a) χ _ (Q.isOpen.isOpenMap_subtype_val O op)
    ⟨_,mem,rfl⟩ ?_ V ov one
  rintro x hx ⟨y,hy,e⟩
  exact moves x hx ((show y = atLevel δ Q.toSubgroup x from Subtype.ext e) ▸ hy)

end
end ACSP.Arithmetic.Dihedral
