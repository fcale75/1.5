import ACSP.DihedralThetaShear
import ACSP.DihedralTransvectionLift

/-! # Orthogonal points have commuting lifts by covariance under transvections -/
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

theorem normal_partner {x : W} (hx : x ≠ 0) : ∃ y : W, pairing τ x y = 1 := by
  classical
  obtain ⟨v,hv⟩ : ∃ v : W, pairing τ x v ≠ 0 := by
    by_contra! h
    exact hx (separates x h)
  refine ⟨(pairing τ x v)⁻¹ • v,?_⟩
  have eq (a : ZMod p) : pairing τ x (a • v) = a * pairing τ x v := by
    simp only [pairing,Finset.mul_sum,area,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [eq,inv_mul_cancel₀ hv]

def LiftsTransvections : Prop :=
  ∀ z : W, ∃ g : V ≃ₗ[k] V, Nonempty (D.LiftOver g
    (fun t => e (e.symm t + pairing τ z (e.symm t) • z)))

variable [IsAlgClosed k] [Nontrivial V]

theorem orthogonal_lifts (lift : LiftsTransvections τ D e)
    {z x : W} (h : pairing τ z x = 0) : Commute (D.lift (e z)) (D.lift (e x)) := by
  by_cases hz : z = 0
  · rw [hz,map_zero,D.zero]
    exact Commute.one_left _
  obtain ⟨y,hy⟩ := normal_partner τ hz
  obtain ⟨g,⟨f⟩⟩ := lift z
  apply Commute.symm
  apply D.shear_commute f (y := e y)
  · simp only [AddEquiv.symm_apply_apply,h,zero_smul,add_zero]
  simp only [AddEquiv.symm_apply_apply,hy,one_smul,map_add]

theorem orthogonal_commute (lift : LiftsTransvections τ D e) (a b : T)
    (h : pairing τ (e.symm (D.E.q a).toAdd) (e.symm (D.E.q b).toAdd) = 0) :
    Commute a b := by
  apply D.commute_transfer (orthogonal_lifts τ D e lift h)
  · rw [D.over,AddEquiv.apply_symm_apply]; rfl
  rw [D.over,AddEquiv.apply_symm_apply]; rfl

end
end ACSP.Arithmetic.Dihedral.RankOne
