import ACSP.DihedralOrthogonalLifts

/-! # Identifying the commutator pairing up to scalar

For a given nonzero point, the kernel of its commutator contains
the orthogonal hyperplane. If it also contained a point outside
that hyperplane, the chosen point would be in the radical.
-/
namespace ACSP.Arithmetic.Dihedral.RankOne
open Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] (τ : Equiv.Perm I)
local notation "vec" => (Fin 2 → ZMod p)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℤ_[p]
local notation "red" => (RingHom.mapMatrix (m := Fin 2) (PadicInt.toZMod (p := p)))

local notation "W" => (I → Fin 2 → ZMod p)
variable {k V T M : Type} [Field k] [AddCommGroup V] [Module k V] [Group T]
    [AddCommGroup M] (D : OddTheta p k V T M) (e : (I → Fin 2 → ZMod p) ≃+ M)

theorem pairing_sub_multiple (w z x : W) (c : ZMod p) :
    pairing τ (w - c • z) x = pairing τ w x - c * pairing τ z x := by
  simp only [pairing,Finset.mul_sum,← Finset.sum_sub_distrib,area,Pi.smul_apply,
    Pi.sub_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

variable [IsAlgClosed k] [Nontrivial V]

theorem pairing_of_transvections (perfect : D.PerfectPairing)
    (lift : LiftsTransvections τ D e) : ProductPairing D e τ := by
  intro a b
  refine ⟨fun h => ?_,orthogonal_commute τ D e lift a b⟩
  let z := e.symm (D.E.q a).toAdd
  let x := e.symm (D.E.q b).toAdd
  by_contra nz
  have zero : D.E.q b = 1 := by
    apply perfect
    intro t
    let w := e.symm (D.E.q t).toAdd
    let c := pairing τ w x / pairing τ z x
    have eq : e.symm (D.E.q (t * (a ^ c.val)⁻¹)).toAdd = w - c • z := by
      rw [map_mul,map_inv,map_pow,toAdd_mul,toAdd_inv,toAdd_pow,map_add,map_neg,map_nsmul]
      rw [← Nat.cast_smul_eq_nsmul (R := ZMod p),ZMod.natCast_zmod_val,sub_eq_add_neg]
    have u : Commute (t * (a ^ c.val)⁻¹) b := by
      apply orthogonal_commute τ D e lift
      rw [eq,pairing_sub_multiple]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ nz).symm
    have v := u.mul_left (h.pow_left c.val)
    rw [inv_mul_cancel_right] at v
    exact v.symm
  apply nz
  simp [zero,pairing,area]

end
end ACSP.Arithmetic.Dihedral.RankOne
