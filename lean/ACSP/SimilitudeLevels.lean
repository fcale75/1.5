import ACSP.PrincipalLimit
import ACSP.SurfaceKernel

/-!
# The principal groups with the multiplier included

Represent the multiplier by a scalar matrix in one extra factor.
The same congruence filtration then controls every coordinate.
-/
namespace ACSP.Picard.Sim
open Matrix Shear Depth
open scoped Matrix
noncomputable section
variable {I : Type} {t q m : ℕ} [Fact t.Prime]
local notation "O" => PadicInt.subring t

def addScalar (t : ℕ) [Fact t.Prime] (I : Type) :
    GroupAt ℚ_[t] I →* GroupAt ℚ_[t] (Option I) where
  toFun g := (1,fun j => j.elim
    (Units.map (algebraMap ℚ_[t] (Mat ℚ_[t])).toMonoidHom g.1) g.2)
  map_one' := by
    refine Prod.ext rfl (funext fun j => ?_)
    cases j
    · exact map_one (Units.map _)
    · rfl
  map_mul' x y := by
    refine Prod.ext (one_mul _).symm (funext fun j => ?_)
    cases j
    · exact map_mul (Units.map _) x.1 y.1
    · rfl

theorem scalar_block (g : GroupAt ℚ_[t] I) :
    blockMap none (addScalar t I g) = g.1.val • (1 : Mat ℚ_[t]) := by
  change algebraMap ℚ_[t] (Mat ℚ_[t]) g.1.val = _
  exact Algebra.algebraMap_eq_smul_one _

theorem scalar_entry (b : O) (g : GroupAt ℚ_[t] I) :
    (∃ X : Mat O, blockMap none (addScalar t I g) = entry b X) ↔
      ∃ x : O, g.1.val = (O).subtype (1 + b * x) := by
  rw [scalar_block]
  constructor
  · rintro ⟨X,eq⟩
    refine ⟨X 0 0,?_⟩
    have e := congrArg (fun A : Mat ℚ_[t] => A 0 0) eq
    simpa [entry_val] using e
  rintro ⟨x,hx⟩
  refine ⟨x • 1,?_⟩
  rw [hx,entry_val]
  ext i j
  simp [Matrix.one_apply]
  split <;> simp

def fullLevel (t : ℕ) [Fact t.Prime] (I : Type) (q : ℕ) : Subgroup (GroupAt ℚ_[t] I) :=
  (P t (Option I) (2*q+1)).comap (addScalar t I)

theorem mem_full {g : GroupAt ℚ_[t] I} : g ∈ fullLevel t I q ↔ Deep q g := by
  constructor
  · intro hg
    exact ⟨(scalar_entry _ _).mp (hg.2 none),fun i => hg.2 (some i)⟩
  intro h
  refine ⟨rfl,fun j => ?_⟩
  cases j with
  | none => exact (scalar_entry _ _).mpr h.1
  | some i => exact h.2 i

theorem full_anti (h : q ≤ m) : fullLevel t I m ≤ fullLevel t I q := by
  intro g hg
  refine ⟨hg.1,fun j => ?_⟩
  obtain ⟨X,hX⟩ := hg.2 j
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show 2*q+2 ≤ 2*m+2 by omega)
  refine ⟨(t:O)^r • X,?_⟩
  change ((addScalar t I g).2 j).val = entry ((t:O)^(2*m+2)) X at hX
  rw [hX,hr,pow_add,entry,entry,mul_smul]

theorem full_cont (j : Option I) :
    Continuous fun g : GroupAt ℚ_[t] I => blockMap j (addScalar t I g) := by
  cases j with
  | none =>
    simp only [scalar_block]
    exact (Units.continuous_val.comp continuous_fst).smul continuous_const
  | some i => exact block_cont i

theorem full_open [Finite I] (q : ℕ) : IsOpen (fullLevel t I q : Set (GroupAt ℚ_[t] I)) := by
  let b := (t:O)^(2*q+2)
  have nz : b.val ≠ 0 := by
    unfold b
    rw [Subring.coe_pow,Subring.coe_natCast]
    exact pow_ne_zero _ (padic_nz t)
  have eq : (fullLevel t I q : Set (GroupAt ℚ_[t] I)) =
      ⋂ j : Option I, {g | ∃ X : Mat O, blockMap j (addScalar t I g) = entry b X} := by
    ext g
    rw [Set.mem_iInter]
    exact ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩
  rw [eq]
  exact isOpen_iInter_of_finite fun j => (entry_open b nz).preimage (full_cont j)

end
end ACSP.Picard.Sim

