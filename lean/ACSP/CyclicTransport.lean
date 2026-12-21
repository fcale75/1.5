import ACSP.CyclicArithmetic
import ACSP.MoveEigenforms

/-! # Transporting the average and the Hecke operator at the same time -/
namespace ACSP.ClassSet.Transport
open DoubleCoset Detection
noncomputable section
variable {A K D : Type} [Group A] [Field K] [NormedDivisionRing D]
    {Γ U V : Subgroup A} {a z : A} (h : Transport U V a)

include h in
theorem mem_commuting (c : Commute z a) : z ∈ U ↔ z ∈ V := by
  rw [h,mul_assoc,c.eq,inv_mul_cancel_left]

include h in
theorem division_level {v : Factor Dˣ A} (ha : v.proj a = 1) (hu : DivisionLevel v U) :
    DivisionLevel v V := by
  have mem (x) := h.mem_commuting (v.apart x a ha)
  constructor
  · intro x hx
    have t := (h.inv _).mp hx
    rw [inv_inv] at t
    have s := hu.factor _ t
    rw [map_mul v.proj,map_mul v.proj,map_inv,ha,one_mul,inv_one,mul_one] at s
    exact (mem _).mp s
  obtain ⟨b,hb⟩ := hu.ball
  exact ⟨b,fun x => (mem x).symm.trans (hb x)⟩

theorem translate_move (c : Commute z a) (hu : z ∈ Subgroup.normalizer (U : Set A))
    (hv : z ∈ Subgroup.normalizer (V : Set A)) (f : Classes Γ V → K) :
    translate K Γ U z (h.move Γ K f) = h.move Γ K (translate K Γ V z f) := by
  funext x
  rw [← out_eq' x,translate_apply hu,h.move_mk,h.move_mk,translate_apply hv,
    mul_assoc,c.eq,mul_assoc]

theorem moving_move (c : Commute z a) (hu : z ∈ Subgroup.normalizer (U : Set A))
    (hv : z ∈ Subgroup.normalizer (V : Set A)) (f : Classes Γ V → K) (n : ℕ) :
    moving K Γ U z n (h.move Γ K f) = h.move Γ K (moving K Γ V z n f) := by
  have pow (m : ℕ) : (translate K Γ U z ^ m) (h.move Γ K f) =
      h.move Γ K ((translate K Γ V z ^ m) f) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ',pow_succ' _ m,Module.End.mul_apply,Module.End.mul_apply,ih,
        h.translate_move c hu hv]
  simp only [moving,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
    LinearMap.sum_apply,map_sub,map_sum,map_smul,pow]

variable [TopologicalSpace A] [IsTopologicalGroup A]

theorem adjusted_move (c : Commute z a) (hu : z ∈ Subgroup.normalizer (U : Set A))
    (hv : z ∈ Subgroup.normalizer (V : Set A)) (f : Classes Γ V → K) (n : ℕ) (b : K)
    (p : HeckePlace U) (q : HeckePlace V) (eq : a⁻¹ * p.element * a = q.element) :
    adjusted Γ U z n b p.S (h.move Γ K f) =
      h.move Γ K (adjusted Γ V z n b q.S f) := by
  simp only [adjusted,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.smul_apply,
    LinearMap.sub_apply,LinearMap.id_apply,map_add,map_smul,map_sub,h.moving_move c hu hv,
    h.hecke_move p q eq]

end
end ACSP.ClassSet.Transport
