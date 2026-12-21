import ACSP.LiftTrace

/-!
# The same depth character on the special unitary group and the tower

In the split coordinates the special unitary group has one SL₃
factor at each place. We compare the character defined in terms of
the local field with the residue character, using an actual lift of
each trace-zero direction.
-/
namespace ACSP.Picard
open Matrix Shear Frequency
open scoped Matrix

variable {G I : Type} {B F k V L : Type*} [Group G] [CommGroup B] [Field F] [Field k]
    [AddCommGroup V] [Module k V] [Group L] [TopologicalSpace L] [TopologicalSpace F]
    {P : Subgroup G} {O : Subring F} {t q : ℕ} [Fact t.Prime]
    {r : O →+* ZMod t} {ψ : F → kˣ} {ψ₀ : ZMod t → kˣ}
    (D : Blocks P ((t:O)^(q+1)) I (Fin 3) B) (M : Depth.Level O I t (2*q) L)
    {ρ : G →* V ≃ₗ[k] V} {v : V}

def FullSL : Prop :=
  ∀ i : I, ∀ X : Mat O, det (1 + (t:O)^(2*q+1) • X) = 1 →
    ∃ h : L, M.Y h i = O.subtype.mapMatrix X ∧ ∀ j, j ≠ i → M.Y h j = 0

def Inclusion (j : L →* G) : Prop :=
  ∀ h, D.scalar (j h) = 1 ∧ ∀ i, D.matrix i (j h) = M.val i h

namespace Blocks

omit [Fact t.Prime] in
theorem single_place {j : L →* G} (inc : Inclusion D M j)
    (i : I) (X : Mat O) (h : L) (eq : M.Y h i = O.subtype.mapMatrix X)
    (other : ∀ l, l ≠ i → M.Y h l = 0) :
    j h = (D.block i ((t:O)^q • X)).val := by
  apply D.separate
  · exact (inc h).1.trans (D.scalar_block _ _).symm
  intro l
  rw [(inc h).2,M.formula,g]
  by_cases e : l = i
  · subst l
    rw [eq,D.at_block,entry_val,Subring.coe_pow,Subring.coe_natCast]
    have sm : O.subtype.mapMatrix ((t:O)^q • X) = (t:F)^q • O.subtype.mapMatrix X := by
      ext a b
      change O.subtype ((t:O)^q * X a b) = (t:F)^q * _
      rw [map_mul,map_pow,map_natCast]
      rfl
    rw [sm,← mul_smul,← pow_add,show q+1+q = 2*q+1 by omega]
  rw [other _ e,smul_zero,add_zero,D.off_block _ _ e]

omit [TopologicalSpace F] in
theorem same_residue (kernel : ∀ a, r a = 0 → (t:O) ∣ a)
    (i : I) (X Y : Mat O) (res : r.mapMatrix X = r.mapMatrix Y) :
    D.Congr (D.block i ((t:O)^q • X)) (D.block i ((t:O)^q • Y)) := by
  have div (a b : Fin 3) : (t:O) ∣ (X-Y) a b := by
    apply kernel
    have e : r.mapMatrix (X-Y) = 0 := by rw [map_sub,res,sub_self]
    exact congrArg (fun C : Mat (ZMod t) => C a b) e
  choose Z hZ using div
  have h : (t:O)^q • X - (t:O)^q • Y = (t:O)^(q+1) • of Z := by
    rw [← smul_sub,pow_succ,mul_smul,show X-Y = (t:O) • of Z by exact Matrix.ext hZ]
  refine ⟨(D.scalar_block _ _).trans (D.scalar_block _ _).symm,fun j => ?_⟩
  by_cases ne : j = i
  · subst j
    exact ⟨of Z,by rw [D.at_block,D.at_block,entry,entry,← map_sub,add_sub_add_left_eq_sub,
      ← smul_sub,h]⟩
  exact ⟨0,by simp [D.off_block _ _ ne]⟩

variable [Fintype I] (H : Conductor (t:O) r ψ ψ₀)

include H in
theorem single_character (ht : (t:F) ≠ 0) (h : L) (i : I) (X : Mat O)
    (eq : M.Y h i = O.subtype.mapMatrix X)
    (other : ∀ l, l ≠ i → M.Y h l = 0) :
    M.character ht H.add H.trivial h = ψ₀ (r (X 0 0) - r (X 1 1)) := by
  change ψ (M.weight h) = _
  unfold Depth.Level.weight
  rw [Finset.sum_eq_single i,eq,← map_sub,← H.induce,Subring.coe_natCast,
    div_eq_mul_inv,mul_comm]
  · rfl
  · intro j _ ne
    simp [other j ne]
  · simp

include H in
theorem unitary_character (ht : (t:F) ≠ 0) (full : FullSL M)
    {j : L →* G} (inc : Inclusion D M j)
    (deep : ∀ i X, ρ (D.block i ((t:O)^(q+1) • X)).val v = v)
    (eig : Eigen (ρ.comp j) (M.character ht H.add H.trivial) v) :
    D.TraceZero ψ₀ r ρ v := by
  intro i X tr
  obtain ⟨Y,red,det⟩ := lift_trace_zero H.units H.red H.kernel (2*q) X tr
  obtain ⟨h,eq,other⟩ := full i Y det
  have act : ρ (j h) v = (M.character ht H.add H.trivial h : k) • v := eig h
  have same (l) : r (Y l l) = r (X l l) :=
    congrArg (fun A : Mat (ZMod t) => A l l) red
  rw [D.single_place M inc i Y h eq other,single_character M H ht h i Y eq other,
    same,same] at act
  exact (D.equal_on (ρ := ρ.comp P.subtype) deep
    (D.same_residue H.kernel i X Y red.symm)).trans act

end Blocks
end ACSP.Picard
