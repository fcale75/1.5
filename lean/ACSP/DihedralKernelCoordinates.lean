import ACSP.DihedralTorsionBasis

/-! # Counting the kernel on a product of elliptic curves -/
namespace ACSP.Arithmetic.Dihedral.RankOne
open Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I]
local notation "vec" => (Fin 2 → ZMod p)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℤ_[p]
local notation "red" => (RingHom.mapMatrix (m := Fin 2) (PadicInt.toZMod (p := p)))

namespace TwoBases
variable {b : Matrix (Fin 2) (Fin 2) ℤ_[p]} (d : TwoBases b) {M : Type} [AddCommGroup M]
    (e : (I → Fin 2 → ZMod p) ≃+ M)

theorem killed_iff (x y : ZMod p) :
    (red) b *ᵥ d.point x y = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [point,mulVec_mulVec,← map_mul,d.change,map_mul,← mulVec_mulVec] at h
    have t := congrArg (fun z : vec => (red) (d.target⁻¹).val *ᵥ z) h
    rw [mulVec_mulVec,← map_mul,cancel_left,map_one,one_mulVec,mulVec_zero] at t
    simpa [mulVec,dotProduct,Fin.sum_univ_two,RingHom.mapMatrix_apply,elementary]
      using congrFun t 0
  rintro rfl
  exact d.killed _

def onKernel (y : I → ZMod p) : kernel b e :=
  ⟨e (fun i => d.point 0 (y i)),fun i => by
    rw [AddEquiv.symm_apply_apply]
    exact d.killed _⟩

omit [Fintype I] in
theorem kernel_bijective : Function.Bijective (d.onKernel e) := by
  constructor
  · intro y z h
    have eq := e.injective (congrArg Subtype.val h)
    exact funext fun i => ((d.point_eq _ _ _ _).mp (congrFun eq i)).2
  intro t
  choose x y h using fun i => d.point_surj (e.symm t.val i)
  refine ⟨y,Subtype.ext (e.symm.injective ?_)⟩
  change e.symm (e _) = _
  rw [AddEquiv.symm_apply_apply]
  funext i
  have a := t.property i
  rw [h i,d.killed_iff] at a
  rw [h i,a]

include d in
theorem kernel_card : Nat.card (kernel b e) = p ^ Fintype.card I := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (d.kernel_bijective e)),
    Nat.card_fun,Nat.card_zmod,Nat.card_eq_fintype_card]

end TwoBases
end
end ACSP.Arithmetic.Dihedral.RankOne
