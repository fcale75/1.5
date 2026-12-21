import ACSP.LocalCyclotomicRoot

/-! # Inertia acts transitively on primitive p-power roots -/
namespace ACSP.LocalInertia
open Filter Topology IsUltrametricDist FiniteIdeles
noncomputable section
attribute [local instance] ACSP.LocalInertia.closureNorm ACSP.LocalInertia.ultra
variable {p : ℕ} [Fact p.Prime]
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [CharZero K]
local notation "Ω" => AlgebraicClosure K
local notation "G" => Gal(AlgebraicClosure K/K)


/-- A nonempty inertia orbit already accounts for the full valuation
of the product of all the differences from one. -/
theorem cyclotomic_transitive (small : ‖(p : K)‖ < 1)
    (uniform : ∀ x : K, ‖x‖ < 1 → ‖x‖ ≤ ‖(p : K)‖) {n : ℕ} {x y : Ω}
    (hx : IsPrimitiveRoot x (p^(n+1))) (hy : IsPrimitiveRoot y (p^(n+1))) :
    ∃ g ∈ inertia K, g x = y := by
  classical
  let R := primitiveRoots (p^(n+1)) Ω
  let S := {a : Ω | ∃ g ∈ inertia K, g x = a}
  have pos := pow_pos (Fact.out : p.Prime).pos (n+1)
  have sub : S ⊆ (R : Set Ω) := by
    rintro _ ⟨g,_,rfl⟩
    exact (mem_primitiveRoots pos).mpr (hx.map_of_injective g.injective)
  let T := R.filter (· ∈ S)
  have inc : T ⊆ R := Finset.filter_subset _ _
  have mem (a) : a ∈ T ↔ ∃ g ∈ inertia K, g x = a :=
    ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨sub h,h⟩⟩
  let z := ∏ a ∈ T, (1-a)
  have fix (g) (hg : g ∈ inertia K) : g z = z := by
    unfold z
    rw [map_prod]
    refine Finset.prod_bij (fun a _ => g a) ?_ (fun _ _ _ _ e => g.injective e) ?_ ?_
    · intro a ha
      obtain ⟨h,hh,rfl⟩ := (mem a).mp ha
      exact (mem _).mpr ⟨g*h,Subgroup.mul_mem _ hg hh,rfl⟩
    · intro b hb
      obtain ⟨h,hh,rfl⟩ := (mem b).mp hb
      exact ⟨_,(mem _).mpr ⟨g⁻¹*h,Subgroup.mul_mem _ (Subgroup.inv_mem _ hg) hh,rfl⟩,
        g.apply_symm_apply _⟩
    · intro a _
      rw [map_sub,map_one]
  obtain ⟨a,ha⟩ := value z fix
  have lt : ‖z‖ < 1 := product_small small inc ⟨x,(mem x).mpr ⟨1,Subgroup.one_mem _,rfl⟩⟩
  have bound : ‖z‖ ≤ ‖(p:K)‖ := ha.ge.trans (uniform a (ha.trans_lt lt))
  apply (mem y).mp
  by_contra out
  have rest : (R \ T).Nonempty :=
    ⟨y,Finset.mem_sdiff.mpr ⟨(mem_primitiveRoots pos).mpr hy,out⟩⟩
  have small := product_small small (Finset.sdiff_subset (s := R) (t := T)) rest
  have e : (∏ b ∈ R \ T, (1-b)) * z = (p:Ω) :=
    (Finset.prod_sdiff inc).trans (root_product hx)
  have norm := congrArg (fun t : Ω => ‖t‖) e
  rw [norm_mul,← map_natCast (algebraMap K Ω),norm_base] at norm
  have positive : 0 < ‖(p : K)‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  exact norm.not_lt ((mul_le_mul_of_nonneg_left bound (norm_nonneg _)).trans_lt
    (mul_lt_of_lt_one_left positive small))

end
end ACSP.LocalInertia
