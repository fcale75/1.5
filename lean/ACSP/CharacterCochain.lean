import ACSP.SmallCircle

/-!
# A continuous cochain with prescribed differences on the kernel

Fix one representative of each left coset of VN. Write x = r v c
with v in V and c in N. The value f(c) is independent of the choice
of v,c because f vanishes on V ∩ N. Invariance under conjugation makes
this function constant on xV.
-/
namespace ACSP.Kernel
open Topology
attribute [local instance] conjugation
noncomputable section
variable {E : Type} [Group E] (V N : Subgroup E) [N.Normal]

def cosetRep (x : E) : E := (QuotientGroup.mk (s := V ⊔ N) x).out

theorem decompose_rep (x : E) : ∃ v : V, ∃ c : N,
    cosetRep V N x * v.val * c.val = x := by
  have h : (cosetRep V N x)⁻¹ * x ∈ V ⊔ N :=
    QuotientGroup.eq.mp (QuotientGroup.out_eq' _)
  obtain ⟨v,hv,c,hc,e⟩ := Subgroup.mem_sup_of_normal_right.mp h
  exact ⟨⟨v,hv⟩,⟨c,hc⟩,by rw [mul_assoc,e,mul_inv_cancel_left]⟩

variable [TopologicalSpace E] (f : circleCharacters E N)

theorem rep_unique (zero : ∀ c : N, c.val ∈ V → f.val c = 0)
    {r : E} {v w : V} {c d : N} (h : r*v.val*c.val = r*w.val*d.val) :
    f.val c = f.val d := by
  have e : (c*d⁻¹).val = (v⁻¹*w).val := by
    rw [mul_assoc,mul_assoc] at h
    have a := mul_left_cancel h
    change c.val * d.val⁻¹ = v.val⁻¹ * w.val
    rw [eq_inv_mul_iff_mul_eq,← mul_assoc,a,mul_inv_cancel_right]
  have z := zero (c*d⁻¹) (e.symm ▸ (v⁻¹*w).property)
  rw [← inv_mul_cancel_right c d, f.property.1,z,zero_add]

variable [IsTopologicalGroup E]

theorem character_cochain (op : IsOpen (V : Set E))
    (zero : ∀ c : N, c.val ∈ V → f.val c = 0) :
    ∃ t : E → Circle, Continuous t ∧ t 1 = 0 ∧
      ∀ (x : E) (c : N), t (x*c.val) = t x + f.val c := by
  choose v a ha using decompose_rep V N
  let s := fun x => f.val (a x)
  have eval (x : E) (w : V) (c : N)
      (h : cosetRep V N x * w.val * c.val = x) : s x = f.val c :=
    rep_unique V N f zero ((ha x).trans h.symm)
  have rep (x y : E) (hy : y ∈ V ⊔ N) : cosetRep V N (x*y) = cosetRep V N x :=
    congrArg Quotient.out (QuotientGroup.mk_mul_of_mem x hy)
  have right (x : E) (c : N) : s (x*c.val) = s x + f.val c := by
    rw [eval (x*c.val) (v x) (a x*c) (by
      rw [rep _ _ ((le_sup_right : N ≤ V ⊔ N) c.property),Subgroup.coe_mul,← mul_assoc,ha])]
    exact f.property.1 _ _
  have same (x : E) (w : V) : s (x*w.val) = s x := by
    rw [eval (x*w.val) (v x*w) (w.val⁻¹ • a x) (by
      rw [rep _ _ ((le_sup_left : V ≤ V ⊔ N) w.property),Subgroup.coe_mul]
      change cosetRep V N x * ((v x).val*w.val) *
        (w.val⁻¹ * (a x).val * (w.val⁻¹)⁻¹) = x*w.val
      rw [inv_inv,mul_assoc (cosetRep V N x),mul_assoc (v x).val,
        ← mul_assoc w.val, mul_inv_cancel_left,← mul_assoc,← mul_assoc,ha])]
    exact f.property.2.2 _ _
  have lc : IsLocallyConstant s := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have n := (op.preimage (show Continuous (fun y : E => x⁻¹*y) from
      continuous_const.mul continuous_id)).mem_nhds
      (show x⁻¹*x ∈ V by rw [inv_mul_cancel]; exact V.one_mem)
    filter_upwards [n] with y hy
    simpa only [mul_inv_cancel_left] using same x ⟨x⁻¹*y,hy⟩
  refine ⟨fun x => s x - s 1,lc.continuous.sub continuous_const,sub_self _,fun x c => ?_⟩
  dsimp only
  rw [right,add_sub_right_comm]

end
end ACSP.Kernel
