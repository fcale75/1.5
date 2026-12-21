import ACSP.CosetAverage

/-!
# Sums of differences on the kernel of the test character

If a function is fixed by h, and u and h have the same character,
then the difference of its restrictions to the cosets of u and 1
is a difference of translates on the kernel. This condition is
linear. It survives arbitrary denominators in a characteristic-zero
eigenbasis before returning to an integral class function.
-/
namespace ACSP.Hecke
open Module Wild
noncomputable section

variable {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    {R K k : Type*} [Field K] [CommRing R] [Field k]

def differences (N : Type) (K : Type*) [Group N] [TopologicalSpace N] [Field K] :
    Submodule K (N → K) :=
  Submodule.span K {f | ∃ g : N → K, IsLocallyConstant g ∧
    ∃ a : N, ∀ x, f x = g (x*a) - g x}

theorem differences_lc {f : N → K} (mem : f ∈ differences N K) : IsLocallyConstant f := by
  refine (show differences N K ≤ functions N K from ?_) mem
  apply Submodule.span_le.mpr
  rintro _ ⟨g,hg,a,h⟩
  rw [funext h]
  exact (hg.comp_continuous (continuous_id.mul continuous_const)).sub hg

omit [IsTopologicalGroup N] in
theorem differences_avg (A : Average N K) {f : N → K} (mem : f ∈ differences N K) :
    A.integral f = 0 := by
  refine (show differences N K ≤ A.integral.ker from ?_) mem
  apply Submodule.span_le.mpr
  rintro z ⟨g,hg,a,h⟩
  change A.integral z = 0
  rw [show z = (fun x => g (x*a)) - g from funext h,map_sub,A.right _ hg,sub_self]

variable {C : Type*} (p q : N → C)

def compareCosets (K : Type*) [Field K] (p q : N → C) : (C → K) →ₗ[K] N → K :=
  LinearMap.funLeft K K p - LinearMap.funLeft K K q

omit [IsTopologicalGroup N] in
theorem difference_of_shift {f : C → K} (lc : IsLocallyConstant (f ∘ q))
    (a : N) (h : ∀ x, f (p x) = f (q (x*a))) : compareCosets K p q f ∈ differences N K :=
  Submodule.subset_span ⟨f ∘ q,lc,a,fun x => congrArg (· - f (q x)) (h x)⟩

variable {I : Type*} [Fintype I] (B : Basis I K (C → K))

omit [IsTopologicalGroup N] in
theorem compare_basis {f : C → K}
    (h : ∀ i, B.coord i f ≠ 0 → compareCosets K p q (B i) ∈ differences N K) :
    compareCosets K p q f ∈ differences N K := by
  rw [← B.sum_repr f,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  by_cases z : B.repr f i = 0
  · rw [z,zero_smul]
    exact Submodule.zero_mem _
  exact Submodule.smul_mem _ _ (h i z)

variable [CompactSpace N] [TotallyDisconnectedSpace N]

theorem no_constant_difference (σ : R →+* k) (ι : R →+* K) (inj : Function.Injective ι)
    (orders : ∀ H : OpenNormalSubgroup N, (Nat.card (N ⧸ H.toOpenSubgroup.toSubgroup) : k) ≠ 0)
    [CharZero K] (f : C → R) (c : k) (same : ∀ x, σ (f (p x)) - σ (f (q x)) = c)
    (mem : compareCosets K p q (ι ∘ f) ∈ differences N K) : c = 0 := by
  have good (H : OpenNormalSubgroup N) : (Nat.card (N ⧸ H.toOpenSubgroup.toSubgroup) : K) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    intro e
    have h := orders H
    rw [e,Nat.cast_zero] at h
    exact h rfl
  obtain ⟨A⟩ := exists_average good
  have eq : ι ∘ (fun x => f (p x) - f (q x)) = compareCosets K p q (ι ∘ f) :=
    funext fun x => map_sub ι _ _
  apply A.reduction σ ι inj orders (fun x => f (p x) - f (q x)) _ _ c
  · intro x
    rw [map_sub,same]
  · rw [eq]
    exact differences_lc mem
  · rw [eq]
    exact differences_avg A mem

end
end ACSP.Hecke
