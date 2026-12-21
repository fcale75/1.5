import ACSP.UniformSignedOperators
import ACSP.SpectralMaximal

/-! # Express a difference by translates of either sign

To eliminate a coordinate with nonzero Hecke eigenvalue modulo the
maximal ideal, raise that eigenvalue to a power whose reduction is one.
No scalar coefficients other than one are needed in the residue field. -/
namespace ACSP.ClassSet
open DoubleCoset Module Hecke Matrix Picard
noncomputable section
variable {k I A T G : Type} [Field k] [CharP k 2] [Group A] [Group T] [Group G]
    {e : T →* A} {i : G →* T} {u : T} {Γ U : Subgroup A} {ε : A → Bool}
    {n : ℕ}
namespace OddShift

variable {R K L Q W J : Type} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [AddCommGroup L] [Module R L] [Group W]
    [Finite I] {σ : R →+* k} {π : L →ₛₗ[σ] A → k} {S : Q → Finset A}
    (D : Systems σ (algebraMap R K) π (fun q => neighbors k (S q)) I W)
    {sign : Q → Bool} (basis : I → L) [DecidableEq I]
    (dual : ∀ a b, D.coord a (basis b) = if a = b then 1 else 0)
    (primes : AllPrecisions D sign)
    (support : ∀ q d, d ∈ S q → Allowed e i u ε (sign q) d)

variable (sgn : Sign e Γ ε)

include dual primes support sgn in
theorem either_power [Finite J] (v : J → L) (q : Q) (m : ℕ) (pos : 0 < m) (s : Bool) :
    SumAt e i u ε s (fun j => π (v j)) (fun j => π ((D.T q ^ m) (v j))) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa only [Nat.zero_add,pow_one] using either_sign D basis dual primes support v q s
    | succ m =>
      have out := either_sign D basis dual primes support (fun j => (D.T q ^ (m+1)) (v j)) q false
      simpa only [Bool.false_xor,pow_succ' _ (m+1),Module.End.mul_apply] using
        out.comp (ih (by omega)) sgn

omit [DecidableEq I] [CharP k 2] [Finite I] [IsDomain R] [IsFractionRing R K] in
theorem coord_power (l : I) (q : Q) (m : ℕ) (x : L) :
    D.coord l ((D.T q ^ m) x) = algebraMap R K (D.eig l q ^ m) * D.coord l x := by
  induction m with
  | zero => rw [pow_zero,pow_zero,map_one,one_mul,Module.End.one_apply]
  | succ m ih =>
    rw [pow_succ',Module.End.mul_apply,D.eigen,ih,← mul_assoc,← map_mul,← pow_succ']

variable [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
set_option maxHeartbeats 1200000 in
include dual primes support sgn in
theorem eliminate [Finite J] (v : J → L) (X : J → A → k)
    (start : SumAt e i u ε false X (fun j => π (v j)))
    (detect : ∀ l, (∃ j, D.coord l (v j) ≠ 0) → ∃ q, σ (D.eig l q) ≠ 0) :
    SumAt e i u ε true X (fun j => π (v j)) := by
  classical
  have step (F : Finset I) : ∃ w : J → L,
      (∀ l, l ∈ F ∨ (∀ j, D.coord l (v j) = 0) → ∀ j, D.coord l (w j) = 0) ∧
      SumAt e i u ε false X (fun j => π (w j)) ∧
      SumAt e i u ε true X (fun j => π (v j) - π (w j)) := by
    induction F using Finset.induction_on with
    | empty => exact ⟨v,fun l h => h.resolve_left (Finset.notMem_empty _),start,by
        simp only [sub_self]; exact SumAt.zero X⟩
    | @insert l F _ ih =>
      obtain ⟨w,zero,even,odd⟩ := ih
      by_cases vanish : ∀ j, D.coord l (v j) = 0
      · refine ⟨w,fun a h => zero a ?_,even,odd⟩
        rcases h with h|h
        · rcases Finset.mem_insert.mp h with rfl|h
          · exact .inr vanish
          · exact .inl h
        exact .inr h
      obtain ⟨q,nz⟩ := detect l (not_forall.mp vanish)
      obtain ⟨m,pos,one⟩ := evaluation_power (ZMod 2) nz
      let y := fun j => (D.T q ^ m) (w j)
      let z := fun j => (D.eig l q ^ m) • w j - y j
      have eq (j) : π (z j) = π (w j) - π (y j) := by
        unfold z
        rw [map_sub,map_smulₛₗ,map_pow,one,one_smul]
      have both (s : Bool) : SumAt e i u ε s X (fun j => π (y j)) := by
        simpa only [Bool.xor_false] using
          (either_power D basis dual primes support sgn w q m pos s).comp even sgn
      refine ⟨z,?_,?_,?_⟩
      · intro a ha j
        unfold z y
        rw [map_sub,map_smulₛₗ,smul_eq_mul,coord_power]
        by_cases h : a = l
        · rw [h,sub_self]
        rw [zero a (ha.imp_left fun h' => (Finset.mem_insert.mp h').resolve_left h) j,
          mul_zero,mul_zero,sub_self]
      · convert even.add (both false) using 1
        ext j x
        rw [eq,Pi.sub_apply,CharTwo.sub_eq_add]
        rfl
      convert odd.add (both true) using 1
      funext j
      rw [eq,sub_sub_eq_add_sub,add_sub_right_comm]
      rfl
  let _ := Fintype.ofFinite I
  obtain ⟨w,zero,_,done⟩ := step Finset.univ
  have eq (j) : w j = 0 := D.sep _ fun l => zero l (.inl (Finset.mem_univ _)) j
  simpa only [eq,map_zero,sub_zero] using done

end OddShift
end
end ACSP.ClassSet
