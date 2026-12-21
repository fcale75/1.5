import ACSP.AlbertProperDiagonal

/-! # A displacement with diagonal upper corner lies in a quaternionic plane -/
namespace ACSP.Cayley.Double.Corner
open Hermitian Arithmetic NumberField IsDedekindDomain Module Entries
open scoped Matrix Quaternion
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
variable {O : Type} [NormedEntries O] [NormedSpace (v.adicCompletion F) O] [StarRing O]
    [IsScalarTower (v.adicCompletion F) O O] [SMulCommClass (v.adicCompletion F) O O]
    [Nontrivial O] [FiniteDimensional (v.adicCompletion F) O]
    {d : (v.adicCompletion F)ˣ} {S : ScalarStar (v.adicCompletion F) O}
    (M : Composition (v.adicCompletion F) O) (dim : finrank (v.adicCompletion F) O = 8)
    (nd : M.Nondegenerate)
local notation "G" => automorphisms (weights d) S
local notation "J" => space (weights d) S
local notation "e" => (fun i : Fin 3 => (axisIn i 1 : J))
local notation "R" => Orthogonal.reflect (form M)

open Matrix Coordinates Topology Filter
open scoped Matrix.Norms.Elementwise
local notation "W" => weights d

include dim nd in
theorem diagonal_corner (N : Subgroup G) [N.Normal] (proper : N ≠ ⊤)
    (n : G) (hn : n ∈ N) (zero : (n.val (e 2)).val 0 1 = 0) :
    (n.val (e 2)).val 0 0 = (n.val (e 2)).val 1 1 := by
  let p := n.val (e 2)
  change p.val 0 1 = 0 at zero
  have pp : p.val * p.val = p.val :=
    congrArg Subtype.val ((n.property (e 2)).symm.trans (congrArg n.val axis_sq))
  have prod := column_product M p.property pp (scalar_entry M p) (local_axis_trace v M n)
  by_contra diff
  obtain ⟨x,hx,hy⟩ : ∃ x : O, (p.val 0 2 = x ∨ p.val 0 2 = 0) ∧
      (p.val 1 2 = x ∨ p.val 1 2 = 0) := by
    by_cases nz : M.re (p.val 1 1) = 0
    · have nz' : M.re (p.val 0 0) ≠ 0 := by
        intro bad
        apply diff
        change p.val 0 0 = p.val 1 1
        rw [scalar_entry M p 0,scalar_entry M p 1,nz,bad]
      have bot : p.val 1 0 = 0 := by rw [← lower_entry p 0 1,zero]; simp [lower]
      have h := prod 0 1 2
      rw [bot,zero_mul] at h
      exact ⟨_,.inl rfl,.inr ((smul_eq_zero.mp h.symm).resolve_left nz')⟩
    have h := prod 1 0 2
    rw [zero,zero_mul] at h
    exact ⟨_,.inr ((smul_eq_zero.mp h.symm).resolve_left nz),.inl rfl⟩
  obtain ⟨_,_,⟨P,ha,hb,mx,_⟩,_⟩ := M.common_neighbor dim nd x x 1
    ⟨0,by rw [sub_self]; simpa using M.norm_smul 0 0⟩
  obtain ⟨C,inc,_⟩ := P.doubling dim nd ha hb
  apply diff
  apply proper_diagonal v M dim nd N proper n hn P.model C ha hb
  let L := LinearMap.range C.incl
  have mem : x ∈ L := by unfold L; rw [inc]; exact mx
  have rev (i j : Fin 3) (h : p.val i j ∈ L) : p.val j i ∈ L := by
    obtain ⟨u,hu⟩ := h
    rw [← lower_entry p i j,lower,← hu,C.incl_star]
    exact L.smul_mem _ (L.smul_mem _ ⟨_,rfl⟩)
  have real (i : Fin 3) : p.val i i ∈ L := by
    rw [scalar_entry M p i]
    exact L.smul_mem _ ⟨1,C.incl_one⟩
  have h01 : p.val 0 1 ∈ L := zero.symm ▸ L.zero_mem
  have h02 : p.val 0 2 ∈ L := hx.elim (fun h => h.symm ▸ mem) (fun h => h.symm ▸ L.zero_mem)
  have h12 : p.val 1 2 ∈ L := hy.elim (fun h => h.symm ▸ mem) (fun h => h.symm ▸ L.zero_mem)
  intro i j
  change p.val i j ∈ L
  fin_cases i <;> fin_cases j <;> first | exact real _ | assumption | apply rev; assumption

end
end ACSP.Cayley.Double.Corner

