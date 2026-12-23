import ACSP.OddTowerExpansion

/-! # From rank one to a sum of Weil representations

The remaining condition concerns only the stabilizer of a single
nonzero column, for each square class.
-/
namespace ACSP.Sp.PlaneTest
open Matrix Weil Parameter Filter Topology
open scoped Matrix
noncomputable section
variable {I k P V : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    [Field k] {ψ : P → kˣ} {O : Subring P}

omit [DecidableEq I] in
theorem trace_formula (c : Pˣ) (B : Matrix I I P) (x : I → P) :
    trace (point c.val x * B) = c.val * (x ⬝ᵥ B *ᵥ x) := by
  have e : point c.val x = c.val • vecMulVec x x := by
    ext i j
    simp [point,vecMulVec_apply,mul_assoc]
  rw [trace_mul_comm,e,Matrix.mul_smul,mul_vecMulVec,trace_smul,trace_vecMulVec,
    smul_eq_mul,dotProduct_comm]

variable [ProperSpace P] [CharZero P] [CharP k 2] [AddCommGroup V] [Module k V]
    (A : Base O ψ) (i₀ : I) {ρ : GroupSp I P →* V ≃ₗ[k] V}

def scalar (c : Pˣ) : ScalarModel ψ c.val (A.action i₀ c) where
  val := (testFunctions _ _).subtype
  inj := Subtype.val_injective
  lc f := f.property.1
  onto f lc cp := ⟨⟨f,lc,cp⟩,rfl⟩
  shear B h y u := by rw [trace_formula]; exact A.shear _ c B h y u
  changeVars B y u := A.levi _ c B y u

theorem embedding [Nontrivial I] [IsAlgClosed k] (val : ∀ a : P, a ∈ O ∨ a⁻¹ ∈ O)
    (R : LocalRank A.add ρ) (stab : ∀ c : Pˣ, StabTrivial A.add ρ c.val i₀) :
    ∃ J : Type, Nonempty (Coordinates J ρ (A.action i₀)) := by
  have : CompactSpace O := isCompact_iff_compactSpace.mp A.integral.compact
  obtain ⟨r,ne,lim⟩ := Gauss.order A val
  have nz : (r:P) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => ne (by rw [h,Nat.cast_zero]))
  have small := of_rank_bound (A.data val r nz lim) ρ r ne lim R.smooth R.rank
  obtain ⟨c,n,cover⟩ := LocalPower.square_classes P
  let a : c → Pˣ := fun x => Units.mk0 x.val (n _ x.property)
  have reps (b : P) (h : b ≠ 0) : ∃ j t, t ≠ 0 ∧ b = (a j).val * t^2 := by
    obtain ⟨x,hx,t,nt,e⟩ := cover b h
    exact ⟨⟨x,hx⟩,t,nt,e⟩
  obtain ⟨m⟩ := small.coordinates R.fixed (fun j => (a j).ne_zero) reps
    (fun j => A.action i₀ (a j)) (fun j => scalar A i₀ (a j)) (fun j => stab (a j))
  exact ⟨_,⟨⟨fun i => a (m.parameter i),m.p,m.equiv,m.finite,m.detect⟩⟩⟩

end
end ACSP.Sp.PlaneTest
