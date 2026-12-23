import ACSP.DihedralProductComplement

/-! # A copy of integral SL₂ on one degree-one factor

Only one elliptic factor is moved. The tori at the source and
target are both conjugates of the standard integral torus.
-/
namespace ACSP.Arithmetic.Dihedral.RankOne
open Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℤ_[p]
local notation "vec" => (Fin 2 → ZMod p)
local notation "red" => (RingHom.mapMatrix (m := Fin 2) (PadicInt.toZMod (p := p)))
open Levels
variable {I : Type} [DecidableEq I] {M G : Type} [AddCommGroup M] [Group G]
    {e : (I → Fin 2 → ZMod p) ≃+ M} {i : I} {π : G →* Equiv.Perm M}

structure Axis (π : G →* Equiv.Perm M) (e : (I → vec) ≃+ M) (i : I) where
  embed : Group₂ ℤ_[p] →* G
  action : ∀ (g : Group₂ ℤ_[p]) (x : I → vec) j,
    e.symm (π (embed g) (e x)) j = if j = i then (red) g.val *ᵥ x j else x j

namespace Axis
variable (A : Axis π e i) {β : Matrix (Fin 2) (Fin 2) ℤ_[p]}

theorem derived (large : 3 < p) (s : Group₂ ℤ_[p]) (a : ℤ_[p]ˣ) :
    A.embed (adapted s a) ∈ commutator G := by
  rw [adapted,map_mul,map_mul,map_inv]
  exact (inferInstance : (commutator G).Normal).conj_mem _ (torus_mem A.embed large a) _

theorem preserves (g h : Group₂ ℤ_[p]) (eq : β * g.val = h.val * β)
    (x : M) (hx : x ∈ kernel β e) : π (A.embed g) x ∈ kernel β e := by
  obtain ⟨w,rfl⟩ := e.surjective x
  intro j
  have z : (red) β *ᵥ e.symm (e w) j = 0 := hx j
  rw [AddEquiv.symm_apply_apply] at z
  rw [A.action]
  split
  · rw [mulVec_mulVec,← map_mul,eq,map_mul,← mulVec_mulVec,z,mulVec_zero]
  exact z

theorem permutes (d : TwoBases β) (a : ℤ_[p]ˣ) (x : Others p i × ZMod p) :
    π (A.embed (adapted d.source a)) (d.representative e i x) =
      d.representative e i (oneCoordinate (reduceUnit a) (Others p i) x) := by
  apply e.symm.injective
  funext j
  rw [TwoBases.representative,TwoBases.representative,A.action,AddEquiv.symm_apply_apply]
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl,assemble_self,assemble_self,d.scale_point]
    rfl
  rw [ite_eq_right h,assemble_other _ _ _ h,assemble_other _ _ _ h]
  rfl

end Axis
end
end ACSP.Arithmetic.Dihedral.RankOne
