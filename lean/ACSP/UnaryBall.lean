import ACSP.UnarySupport

/-!
# The integral ball in the one-variable representation

A shear of parameter r/c fixes any vector supported on the ring
of integers when r is integral. After the scaled Weyl element,
the support bound gives exactly the same condition. This proves
invariance under the opposite unipotents.
-/
namespace ACSP.Sp.Line
open Axis
noncomputable section
variable {P k : Type*} [Field P] [Field k] [TopologicalSpace P]
    (O : Subring P) [CompactSpace O] (cl : IsClopen (O : Set P))

def ball (k : Type*) [Field k] (O : Subring P) [CompactSpace O]
    (cl : IsClopen (O : Set P)) : EvenSpace k P := by
  classical
  let f := (LocallyConstant.const P (1:k)).indicator cl
  have off (x : P) (hx : x ∉ O) : f x = 0 := LocallyConstant.indicator_of_notMem _ _ hx
  have on (x : P) (hx : x ∈ O) : f x = 1 := LocallyConstant.indicator_of_mem _ _ hx
  refine ⟨f,f.isLocallyConstant,(isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace O)
    ).of_isClosed_subset (f.isLocallyConstant.isOpen_fiber 0).isClosed_compl
    (fun x hx => by_contra fun h => hx (off x h)),?_,by simp⟩
  intro x
  by_cases h : x ∈ O
  · rw [on _ (O.neg_mem h),on _ h]
  rw [off _ (fun z => h (by simpa using O.neg_mem z)),off _ h]

theorem ball_on {x : P} (hx : x ∈ O) : (ball k O cl).val x = 1 :=
  LocallyConstant.indicator_of_mem (LocallyConstant.const P (1:k)) cl hx

theorem ball_off {x : P} (hx : x ∉ O) : (ball k O cl).val x = 0 :=
  LocallyConstant.indicator_of_notMem (LocallyConstant.const P (1:k)) cl hx

theorem ball_period (r : P) (hr : r ∈ O) (x : P) :
    (ball k O cl).val (x+r) = (ball k O cl).val x := by
  by_cases h : x ∈ O
  · rw [ball_on O cl (O.add_mem h hr),ball_on O cl h]
  have ne : x+r ∉ O := fun e => h (by simpa using O.sub_mem e hr)
  rw [ball_off O cl ne,ball_off O cl h]

def integral (O : Subring P) (c : Pˣ) : Subgroup (SL P) :=
  Subgroup.closure {g | ∃ r ∈ O, g = n (c.inv*r) ∨ g = nOpp (c.val*r)}

end
end ACSP.Sp.Line

namespace ACSP.Sp.ThreeVariables
open Axis Line
noncomputable section
variable {P k : Type*} [Field P] [Field k] [TopologicalSpace P] [IsTopologicalRing P]
    [NeZero (2:P)] [LocallyCompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    {ψ : P → kˣ} {c : Pˣ} (M : ThreeVariables ψ c.val)
    (D : CharacterData ψ) {a : SL P →* GroupSp (Fin 3) P} (ha : ActsOnPair 2 a)
    (triv : ∀ x ∈ D.O, ψ x = 1) (half : (2:P)⁻¹ ∈ D.O)

include triv in
theorem upper_fixed (y : EvenSpace k P) (supp : ∀ x, y.val x ≠ 0 → x ∈ D.O)
    (r : P) (hr : r ∈ D.O) : M.unary D c.ne_zero ha (Line.n (c.inv*r)) y = y := by
  apply Subtype.ext
  funext x
  rw [unary_upper]
  by_cases h : y.val x = 0
  · rw [h,mul_zero]
  have eq : c.inv*r*(c.val*x^2) = r*x^2 := by
    rw [← mul_assoc,mul_right_comm c.inv r c.val,c.inv_val,one_mul]
  rw [eq,triv _ (D.O.mul_mem hr (D.O.pow_mem (supp x h) _)),Units.val_one,one_mul]

include half in
theorem swap_support (y : EvenSpace k P)
    (per : ∀ r ∈ D.O, ∀ x, y.val (x+r) = y.val x) (x : P)
    (hx : (M.unary D c.ne_zero ha (swapAt c) y).val x ≠ 0) : x ∈ D.O := by
  rw [swapAt,map_mul,LinearEquiv.mul_apply,unary_diag] at hx
  have h := D.O.mul_mem half (M.weyl_support D c.ne_zero ha y per _ hx)
  rwa [← mul_assoc,← mul_assoc,inv_mul_cancel_left₀ (NeZero.ne (2:P)),
    Units.mul_inv,one_mul] at h

include triv half in
theorem spherical (y : EvenSpace k P) (supp : ∀ x, y.val x ≠ 0 → x ∈ D.O)
    (per : ∀ r ∈ D.O, ∀ x, y.val (x+r) = y.val x) :
    ∀ g ∈ integral D.O c, M.unary D c.ne_zero ha g y = y := by
  let ρ := M.unary D c.ne_zero ha
  let H := (MulAction.stabilizer (EvenSpace k P ≃ₗ[k] EvenSpace k P) y).comap ρ
  suffices e : integral D.O c ≤ H from fun _ h => e h
  apply (Subgroup.closure_le H).mpr
  rintro _ ⟨r,hr,rfl|rfl⟩
  · exact M.upper_fixed D ha triv y supp r hr
  change ρ (nOpp (c.val*r)) y = y
  apply (ρ (swapAt c)).injective
  rw [← LinearEquiv.mul_apply,← map_mul,lower_swap,map_mul,LinearEquiv.mul_apply]
  exact M.upper_fixed D ha triv _ (M.swap_support D ha half y per) _ (D.O.neg_mem hr)

end
end ACSP.Sp.ThreeVariables
