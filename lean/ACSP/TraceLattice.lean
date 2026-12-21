import ACSP.TraceConductor
import ACSP.SymplecticLevel

/-!
# The self-dual lattice used at an odd place

Put the inverse different in the character coordinates and the
integers in the translation coordinates. The stabilizer is obtained
by the same change of scale as in the symplectic chart.
-/
namespace ACSP.Sp.Parameter
open Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {P I : Type} [NontriviallyNormedField P]
    [Fintype I] [DecidableEq I] {O : Subring P} {tr : P →+ ℚ_[p]} {β : Pˣ}

def scaledLattice (O : Subring P) (β : Pˣ) : Set (Vec I P) :=
  scale β '' lattice O

theorem standard_dual (D : TraceDual O tr β) (v : Vec I P) :
    (∀ w ∈ lattice O, tr (β.val * form v w) ∈ PadicInt.subring p) ↔ v ∈ lattice O := by
  obtain ⟨x,y,rfl⟩ := Sp.split v
  constructor
  · intro test
    have single (i : I) (a : P) (ha : a ∈ O) (j : I) : (Pi.single i a : I → P) j ∈ O := by
      by_cases h : j = i
      · simpa [h] using ha
      simp [Pi.single_eq_of_ne h]
    rintro (i|i)
    · apply (D (x i)).mp
      intro a ha
      have e := test (Sum.elim (0 : I → P) (Pi.single i (-a) : I → P)) (by
        rintro (j|j)
        · exact O.zero_mem
        exact single i _ (O.neg_mem ha) j)
      simpa only [form_pair,dotProduct_zero,add_zero,dotProduct_single,mul_neg,neg_neg] using e
    · apply (D (y i)).mp
      intro a ha
      have e := test (Sum.elim (Pi.single i a : I → P) (0 : I → P)) (by
        rintro (j|j)
        · exact single i a ha j
        exact O.zero_mem)
      simpa only [form_pair,dotProduct_zero,neg_zero,zero_add,dotProduct_single] using e
  · intro h w hw
    obtain ⟨u,t,rfl⟩ := Sp.split w
    have a : form (Sum.elim x y) (Sum.elim u t) ∈ O := by
      rw [form_pair]
      apply O.add_mem
      · exact O.neg_mem (O.sum_mem fun i _ => O.mul_mem (h (.inl i)) (hw (.inr i)))
      · exact O.sum_mem fun i _ => O.mul_mem (h (.inr i)) (hw (.inl i))
    simpa only [mul_one] using (D _).mpr a 1 O.one_mem

omit [Fintype I] [DecidableEq I] in
theorem scaled_mem (x : Vec I P) : scale β x ∈ scaledLattice O β ↔ x ∈ lattice O := by
  refine ⟨?_,fun h => ⟨x,h,rfl⟩⟩
  rintro ⟨y,hy,e⟩
  have eq : y = x := by simpa only [undo] using congrArg (scale β⁻¹) e
  exact eq ▸ hy

theorem self_dual (D : TraceDual O tr β) (v : Vec I P) :
    (∀ w ∈ scaledLattice O β, tr (form v w) ∈ PadicInt.subring p) ↔
      v ∈ scaledLattice O β := by
  obtain ⟨x,rfl⟩ : ∃ x, scale β x = v := ⟨_,back β v⟩
  rw [scaled_mem, ← standard_dual D]
  constructor
  · intro h w hw
    rw [← multiplier]
    exact h _ ⟨w,hw,rfl⟩
  · rintro h _ ⟨w,hw,rfl⟩
    rw [multiplier]
    exact h w hw

theorem scaled_stabilizer (O : Subring P) (β : Pˣ) (g : GroupSp I P) :
    Set.MapsTo (act (change β g)) (scaledLattice O β) (scaledLattice O β) ↔
      ∀ i j, g.val i j ∈ O := by
  rw [matrix_lattice]
  constructor
  · intro h v hv
    have e := h ((scaled_mem (β := β) v).mpr hv)
    rw [change_act, scaled_mem] at e
    exact e
  · rintro h _ ⟨w,hw,rfl⟩
    rw [change_act, scaled_mem]
    exact h hw

end
end ACSP.Sp.Parameter
