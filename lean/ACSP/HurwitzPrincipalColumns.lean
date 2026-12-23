import ACSP.HurwitzMultiples

/-! # Testing the symplectic congruence on basis vectors -/
namespace ACSP.Hurwitz.Arithmetic
open Matrix
noncomputable section
open Sp Sp.Parameter.Depth Hermitian Hermitian.QuaternionModel SplitUnitary Module
open ACSP.Arithmetic
open scoped Matrix
variable {I P : Type} [NontriviallyNormedField P] [Fintype I] [DecidableEq I]
    (O : Subring P) (m : ℕ)
local notation "V₀" => Sp.Parameter.lattice (I := I) O

omit [DecidableEq I] [Fintype I] in
theorem multiple_unit (u : Pˣ) (a : u.val ∈ O) (b : u.inv ∈ O) (x : Vec I P) :
    Multiple (V₀) m (u.val • x) ↔ Multiple (V₀) m x := by
  constructor
  · rintro ⟨y,hy,e⟩
    refine ⟨u.inv • y,fun i => O.mul_mem b (hy i),?_⟩
    rw [← smul_comm,← e,smul_smul,u.inv_val,one_smul]
  rintro ⟨y,hy,rfl⟩
  exact ⟨u.val • y,fun i => O.mul_mem a (hy i),smul_comm _ _ _⟩

theorem principal_columns (g : GroupSp I P) :
    Principal O (m : P) g ↔
    ∀ j, Multiple (V₀) m (act g (Pi.single j 1) - Pi.single j 1) := by
  have test (j : I ⊕ I) :
      Multiple (V₀) m (act g (Pi.single j 1) - Pi.single j 1) ↔
      ∀ i, ∃ y ∈ O, (g.val - 1) i j = (m : P)*y := by
    have h : act g (Pi.single j 1) - Pi.single j 1 =
        (g.val-1) *ᵥ Pi.single j 1 := by rw [sub_mulVec,one_mulVec]; rfl
    rw [h,mulVec_single_one]
    refine (multiple_pi (fun _ => (O : Set P)) m _).trans ?_
    exact forall_congr' fun i => by simp only [Multiple,nsmul_eq_mul]; rfl
  simp only [test,Principal]
  exact forall_comm

end
end ACSP.Hurwitz.Arithmetic
