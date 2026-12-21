import ACSP.WeilSpherical
import ACSP.WeilSimilitude

/-! # The stabilizer of the standard symplectic lattice -/
namespace ACSP.Sp.Parameter
open Matrix Topology
noncomputable section
variable {P I : Type} [Field P] [Fintype I] [DecidableEq I] (O : Subring P)

theorem matrix_lattice (g : GroupSp I P) :
    (∀ i j, g.val i j ∈ O) ↔ Set.MapsTo (act g) (lattice O) (lattice O) := by
  refine ⟨fun h x hx i => O.sum_mem fun j _ => O.mul_mem (h i j) (hx j),?_⟩
  intro h i j
  have mem : Pi.single j 1 ∈ lattice O (I := I) := by
    intro l
    rw [Pi.single_apply]
    split <;> simp
  simpa [act,mulVec_single_one] using h mem i

def matrices (I : Type) [Fintype I] [DecidableEq I] : Subgroup (GroupSp I P) where
  carrier := {g | ∀ i j, g.val i j ∈ O}
  one_mem' := (matrix_lattice O 1).mpr (fun _ hx => by rwa [act_one])
  mul_mem' {g h} a b := (matrix_lattice O _).mpr fun x hx => by
    rw [act_mul]
    exact (matrix_lattice O g).mp a ((matrix_lattice O h).mp b hx)
  inv_mem' {g} h := (matrix_lattice O _).mpr fun x => lattice_inv h x

omit [Fintype I] [DecidableEq I] in
theorem scale_lattice (c : Pˣ) (hc : c.val ∈ O) {x : Vec I P} (hx : x ∈ lattice O) :
    scale c x ∈ lattice O := by
  rintro (i|i)
  · exact O.mul_mem hc (hx (.inl i))
  exact hx (.inr i)

theorem transfer_integral (c : Pˣ) (hc : c.val ∈ O) (hi : c.inv ∈ O)
    {g : GroupSp I P} (h : ∀ i j, g.val i j ∈ O) : ∀ i j, (transfer c g).val i j ∈ O := by
  apply (matrix_lattice O _).mpr
  intro x hx
  rw [transfer_act]
  exact scale_lattice O c hc ((matrix_lattice O _).mp h (scale_lattice O c⁻¹ hi hx))

theorem change_integral (c : Pˣ) (hc : c.val ∈ O) (hi : c.inv ∈ O) (g : GroupSp I P) :
    (∀ i j, (change c g).val i j ∈ O) ↔ ∀ i j, g.val i j ∈ O := by
  refine ⟨fun h => ?_,transfer_integral O c hc hi⟩
  have a := transfer_integral O c⁻¹ hi hc (g := transfer c g) h
  rwa [cancel] at a

variable [TopologicalSpace P] [IsTopologicalRing P]

def integralLevel (I : Type) [Fintype I] [DecidableEq I] (op : IsOpen (O : Set P)) :
    OpenSubgroup (GroupSp I P) where
  toSubgroup := matrices O I
  isOpen' := by
    change IsOpen {g : GroupSp I P | ∀ i j, g.val i j ∈ O}
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      op.preimage (continuous_subtype_val.matrix_elem i j)

theorem integralLevel_compact [T2Space P] (op : IsOpen (O : Set P))
    (cp : IsCompact (O : Set P)) : IsCompact (integralLevel O I op : Set (GroupSp I P)) := by
  have closed : IsClosed (symplecticGroup I P : Set (Matrix (I ⊕ I) (I ⊕ I) P)) :=
    isClosed_eq ((continuous_id.matrix_mul continuous_const).matrix_mul
      continuous_id.matrix_transpose) continuous_const
  have h : IsCompact {m : Matrix (I ⊕ I) (I ⊕ I) P | ∀ i j, m i j ∈ O} :=
    isCompact_pi_infinite (s := fun _ : I ⊕ I => {x : I ⊕ I → P | ∀ j, x j ∈ O})
      (fun _ => isCompact_pi_infinite (s := fun _ => (O : Set P)) fun _ => cp)
  have emb : IsClosedEmbedding (Subtype.val : GroupSp I P → Matrix (I ⊕ I) (I ⊕ I) P) := by
    refine ⟨IsEmbedding.subtypeVal,?_⟩
    rw [Subtype.range_val]
    exact closed
  exact emb.isCompact_preimage h

def similitude (c : Pˣ) : GroupSp I P ≃ₜ* GroupSp I P :=
  { change c with
    continuous_toFun := continuous_change c
    continuous_invFun := continuous_change c⁻¹ }

end
end ACSP.Sp.Parameter
