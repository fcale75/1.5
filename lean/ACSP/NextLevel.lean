import ACSP.UnitaryTower
import ACSP.DescentCharacter

/-!
# The next special unitary level

At depth m record the reduction of the integral coordinate of
1+t^m X. Its kernel is the subgroup at depth m+1. The trace
character is trivial on this subgroup and powers of each of its
elements tend to one through powers of t.
-/
namespace ACSP.Depth.Level
open Matrix Shear Picard Filter Topology
open scoped Matrix
noncomputable section

variable {F k I L : Type*} [Field F] [Field k] [Group L] [TopologicalSpace L]
    [TopologicalSpace F] {O : Subring F} {t m : ℕ} [Fact t.Prime]
    {r : O →+* ZMod t} {ψ : F → kˣ} {ψ₀ : ZMod t → kˣ}
    (M : Level O I t m L) (ht : (t:F) ≠ 0)

def integralY (h : L) (i : I) : Mat O :=
  of (fun j l => ⟨M.Y h i j l,Depth.entry (M.integral h i) j l⟩)

omit [Fact t.Prime] in
include ht in
theorem integralY_mul (h l : L) (i : I) :
    M.integralY (h*l) i = M.integralY h i + M.integralY l i +
      (t:O)^(m+1) • (M.integralY h i * M.integralY l i) := by
  have inj : Function.Injective (O.subtype.mapMatrix : Mat O →+* Mat F) :=
    Matrix.map_injective (fun _ _ e => Subtype.ext e)
  apply inj
  rw [map_add,map_add]
  have sm (A : Mat O) : O.subtype.mapMatrix ((t:O)^(m+1) • A) =
      (t:F)^(m+1) • O.subtype.mapMatrix A := by
    ext i j
    change O.subtype ((t:O)^(m+1) * A i j) = _
    rw [map_mul,map_pow,map_natCast]
    rfl
  rw [sm,map_mul]
  exact M.Y_mul ht h l i

def reduction (ht : (t:F) ≠ 0) (r : O →+* ZMod t) : L →* Multiplicative (I → Mat (ZMod t)) :=
  MonoidHom.mk' (fun h => Multiplicative.ofAdd (fun i => r.mapMatrix (M.integralY h i))) (by
    intro h l
    apply Multiplicative.toAdd.injective
    funext i
    change r.mapMatrix (M.integralY (h*l) i) = r.mapMatrix (M.integralY h i) + r.mapMatrix (M.integralY l i)
    rw [M.integralY_mul ht,map_add,map_add]
    have zero (X : Mat O) : r.mapMatrix ((t:O)^(m+1) • X) = 0 := by
      ext a b
      change r ((t:O)^(m+1) * X a b) = 0
      rw [map_mul,map_pow,map_natCast,ZMod.natCast_self,zero_pow (Nat.succ_ne_zero _),zero_mul]
    rw [zero,add_zero])

abbrev nextLevel (ht : (t:F) ≠ 0) (r : O →+* ZMod t) := (M.reduction ht r).ker

theorem next_iff (h : L) : h ∈ M.nextLevel ht r ↔
    ∀ i a b, r (M.integralY h i a b) = 0 := by
  rw [nextLevel,MonoidHom.mem_ker]
  constructor
  · intro e i a b
    exact congrArg (fun x : Multiplicative (I → Mat (ZMod t)) => x.toAdd i a b) e
  intro e
  apply Multiplicative.toAdd.injective
  exact funext fun i => Matrix.ext (e i)

variable (H : Conductor (t:O) r ψ ψ₀)

include H in
theorem next_trivial [Fintype I] (h : L) (mem : h ∈ M.nextLevel ht r) :
    M.character ht H.add H.trivial h = 1 := by
  apply H.trivial
  unfold weight
  apply O.sum_mem
  intro i _
  have zero := (M.next_iff ht h).mp mem
  obtain ⟨a,ha⟩ := H.kernel (M.integralY h i 0 0 - M.integralY h i 1 1)
    (by rw [map_sub,zero,zero,sub_zero])
  have eq : M.Y h i 0 0 - M.Y h i 1 1 = (t:F) * a.val := by
    have e := congrArg O.subtype ha
    rw [map_sub,map_mul,map_natCast] at e
    exact e
  rw [eq,mul_div_cancel_left₀ _ ht]
  exact a.property

variable [IsTopologicalRing F]

include H in
theorem residue_lc : IsLocallyConstant r := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  have lc := H.smooth.comp_continuous
    (continuous_const.mul continuous_subtype_val :
      Continuous (fun z : O => (t:O).val⁻¹ * z.val))
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp lc a] with b eq
  apply Picard.injective H.plus H.nt
  rw [← H.induce,← H.induce]
  exact eq

include H in
theorem next_compact [CompactSpace L] : CompactSpace (M.nextLevel ht r) := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  have eq : (M.nextLevel ht r : Set L) =
      ⋂ i, ⋂ a, ⋂ b, {h | r (M.integralY h i a b) = 0} := by
    ext h
    simpa only [Set.mem_iInter,Set.mem_ofPred_eq,SetLike.mem_coe] using M.next_iff (r := r) ht h
  rw [eq]
  refine isClosed_iInter fun i => isClosed_iInter fun a => isClosed_iInter fun b => ?_
  have ct : Continuous (fun h => M.integralY h i a b) :=
    ((continuous_apply b).comp ((continuous_apply a).comp (M.Y_cont ht i))).subtype_mk _
  exact ((residue_lc H).comp_continuous ct).isClosed_fiber 0

end
end ACSP.Depth.Level
