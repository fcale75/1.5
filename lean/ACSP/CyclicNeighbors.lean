import ACSP.ClassicalInput
import ACSP.PrincipalMap

/-! # Hecke sums after removing invariants of a principal unit

If a acts with odd period n, use n minus the sum of the first n powers
of a. In characteristic two the resulting Hecke operator is the sum
over d a^i for 0 ≤ i ≤ n, keeping terms of odd multiplicity.
-/
namespace ACSP.ClassSet
open DoubleCoset Filter Topology
noncomputable section
variable {A k R : Type*} [Group A] [Field k] [CharP k 2] [CommRing R]
    {Γ U : Subgroup A} {S : Finset A} {a : A} {n : ℕ}

omit [Group A] in
theorem parity_sum {I : Type*} (k : Type*) [Field k] [CharP k 2]
    (s : Finset I) (f : I → A) :
    ∃ t : Finset A, (∀ x ∈ t, ∃ i ∈ s, f i = x) ∧
      ∀ g : A → k, ∑ x ∈ t, g x = ∑ i ∈ s, g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨t,sub,eq⟩ := ih
    have keep (x) (h : x ∈ t) : ∃ j ∈ insert i s, f j = x := by
      obtain ⟨j,hj,rfl⟩ := sub x h
      exact ⟨j,Finset.mem_insert_of_mem hj,rfl⟩
    by_cases h : f i ∈ t
    · refine ⟨t.erase (f i),fun x hx => keep x (Finset.mem_of_mem_erase hx),?_⟩
      intro g
      rw [Finset.sum_insert hi,← eq,← t.sum_erase_add g h,add_comm _ (g (f i)),
        ← add_assoc,CharTwo.add_self_eq_zero,zero_add]
    refine ⟨insert (f i) t,?_,fun g => by rw [Finset.sum_insert hi,Finset.sum_insert h,eq]⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|ht
    · exact ⟨i,Finset.mem_insert_self _ _,rfl⟩
    exact keep x ht

theorem principal_period {D : Type} [NormedDivisionRing D] [IsUltrametricDist D]
    [TopologicalSpace A] {p : ℕ} (odd : Odd p) (hp : ‖(p : D)‖ < 1)
    {d : Dˣ} (hd : d ∈ principalUnits D)
    {j : Dˣ →* A} (ct : Continuous j) (op : IsOpen (U : Set A)) :
    ∃ n : ℕ, Odd n ∧ (j d)^n ∈ U := by
  have lim := (ct.tendsto _).comp (principal_limit hp hd)
  rw [map_one] at lim
  obtain ⟨m,hm⟩ := (lim.eventually (op.mem_nhds U.one_mem)).exists
  exact ⟨p^m,odd.pow,by rw [← map_pow]; exact hm⟩

theorem translate_pow_apply (ha : a ∈ Subgroup.normalizer (U : Set A))
    (v : Classes Γ U → R) (x : A) (m : ℕ) :
    (translate R Γ U a ^ m) v (mk Γ U x) = v (mk Γ U (x * a^m)) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',Module.End.mul_apply,translate_apply ha,ih,mul_assoc,← pow_succ']

theorem translate_period (ha : a ∈ Subgroup.normalizer (U : Set A)) (hn : a^n ∈ U)
    (v : Classes Γ U → R) : (translate R Γ U a ^ n) v = v := by
  funext c
  rw [← out_eq' c,translate_pow_apply ha]
  exact congrArg v (DoubleCoset.eq.mpr ⟨1,Γ.one_mem,_,hn,by rw [one_mul]⟩).symm

def moving (R : Type*) [CommRing R] (Γ U : Subgroup A) (a : A) (n : ℕ) :
    Module.End R (Classes Γ U → R) :=
  (n : R) • LinearMap.id - ∑ i ∈ Finset.range n, translate R Γ U a ^ i

theorem odd_cast_two (k : Type*) [Field k] [CharP k 2] (odd : Odd n) : (n : k) = 1 := by
  obtain ⟨m,rfl⟩ := odd
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_mul,zero_add,Nat.cast_one]

theorem moving_apply (σ : R →+* k) (ha : a ∈ Subgroup.normalizer (U : Set A))
    (odd : Odd n) (hn : a^n ∈ U) (v : Classes Γ U → R) (x : A) :
    σ (moving R Γ U a n v (mk Γ U x)) =
      ∑ i ∈ Finset.range (n+1), σ (v (mk Γ U (x * a^i))) := by
  rw [moving,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
    LinearMap.sum_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
    map_sub,map_mul,map_natCast,odd_cast_two k odd,one_mul,map_sum,
    CharTwo.sub_eq_add,Finset.sum_range_succ_comm,← translate_pow_apply ha v x n,
    translate_period ha hn]
  simp only [translate_pow_apply ha]

theorem moving_neighbors (σ : R →+* k) (ha : a ∈ Subgroup.normalizer (U : Set A))
    (odd : Odd n) (hn : a^n ∈ U) (reps : Representatives U S) (Γ : Subgroup A) :
    ∃ T : Finset A, (∀ x ∈ T, ∃ d ∈ S, ∃ i : ℕ, d * a^i = x) ∧
      ∀ v, reduce σ Γ U (hecke R Γ U S (moving R Γ U a n v)) =
        neighbors k T (reduce σ Γ U v) := by
  obtain ⟨T,sub,eq⟩ := parity_sum k (S ×ˢ Finset.range (n+1)) (fun z => z.1 * a^z.2)
  refine ⟨T,?_,?_⟩
  · intro x hx
    obtain ⟨⟨d,i⟩,hi,rfl⟩ := sub x hx
    exact ⟨d,(Finset.mem_product.mp hi).1,i,rfl⟩
  intro v
  funext x
  change σ (hecke R Γ U S (moving R Γ U a n v) (mk Γ U x)) =
    ∑ y ∈ T, σ (v (mk Γ U (x*y)))
  rw [hecke_apply reps,map_sum,eq (fun y => σ (v (mk Γ U (x*y)))),Finset.sum_product]
  apply Finset.sum_congr rfl
  intro d _
  simp only [moving_apply σ ha odd hn,mul_assoc]

end
end ACSP.ClassSet
