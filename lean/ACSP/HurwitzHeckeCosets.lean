import ACSP.HurwitzHeckeMatch

/-! Computing the transfer on the level subgroup itself.
The cosets, representatives and factors in the transfer are identified explicitly. -/
namespace ACSP.Hurwitz.Hecke
open Words FiniteModel LevelSpace
noncomputable section
variable {k G : Type} [Field k] [CharP k 2] [Group G] {N U : Subgroup H}
    (R : Reduction N G) (t : k) (root : t^2+t+1 = 0)
    (s : Reps U) (inside : ∀ x, s.r x ∈ N)
    (φ : U →* H) (ok : Compatible R t root U φ)
set_option maxHeartbeats 2000000

def levelCosets (N U : Subgroup H) : N ⧸ U.subgroupOf N → H ⧸ U :=
  Quotient.lift (s := QuotientGroup.leftRel (U.subgroupOf N)) (fun n : N => (n.val : H ⧸ U))
    (fun x y h => QuotientGroup.eq.mpr (show x⁻¹ * y ∈ U.subgroupOf N from QuotientGroup.leftRel_apply.mp h))

def levelEquiv (s : Reps U) (inside : ∀ x, s.r x ∈ N) : (N ⧸ U.subgroupOf N) ≃ (H ⧸ U) :=
  Equiv.ofBijective (levelCosets N U) (by
    constructor
    · intro x y
      induction x using QuotientGroup.induction_on with | _ x =>
      induction y using QuotientGroup.induction_on with | _ y =>
      change (x.val : H ⧸ U) = y.val → _
      rw [QuotientGroup.eq,QuotientGroup.eq]
      exact id
    · intro x
      exact ⟨(⟨s.r x,inside x⟩ : N),s.rep x⟩)

def restrictConj (φ : U →* H) (ok : Compatible R t root U φ) : U.subgroupOf N →* N where
  toFun x := ⟨φ ⟨x.val.val,x.property⟩,by
    rw [R.mem,ok.det,ok.odd]
    exact (R.mem _).mp x.val.property⟩
  map_one' := Subtype.ext (map_one φ)
  map_mul' x y := Subtype.ext (map_mul φ ⟨x.val.val,x.property⟩ ⟨y.val.val,y.property⟩)

def levelRep (s : Reps U) (inside : ∀ x, s.r x ∈ N) (x : N ⧸ U.subgroupOf N) : N :=
  ⟨s.r (levelCosets N U x),inside _⟩

theorem levelRep_eq (x : N ⧸ U.subgroupOf N) :
    (levelRep s inside x : N ⧸ U.subgroupOf N) = x :=
  (levelEquiv s inside).injective (s.rep (levelCosets N U x))

def levelStep (s : Reps U) (inside : ∀ x, s.r x ∈ N) (n : N) (x : N ⧸ U.subgroupOf N) : U.subgroupOf N :=
  ⟨(levelRep s inside (n • x))⁻¹ * (n * levelRep s inside x),QuotientGroup.eq.mp (by
    rw [levelRep_eq]
    exact congrArg (fun z : N ⧸ U.subgroupOf N => n • z) (levelRep_eq s inside x).symm)⟩

include ok inside in
theorem level_transfer {W : Type} [AddCommGroup W] {f : N → W} (hf : Eigen R t root f)
    [Fintype (H ⧸ U)] [Fintype (N ⧸ U.subgroupOf N)] (n : N) :
    (∑ x : N ⧸ U.subgroupOf N, f (restrictConj R t root φ ok (levelStep s inside n x))) =
      U.index • f n := by
  have h := hf U s inside φ ok n
  rw [← Equiv.sum_comp (levelEquiv s inside)] at h
  rw [Subgroup.index,Nat.card_eq_fintype_card,← h]
  apply Finset.sum_congr rfl
  intro x _
  induction x using QuotientGroup.induction_on with | _ x =>
  rfl

end
end ACSP.Hurwitz.Hecke
