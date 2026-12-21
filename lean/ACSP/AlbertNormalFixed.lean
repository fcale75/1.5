import ACSP.AlbertProperOverlap

/-! # A proper normal subgroup fixes the third coordinate idempotent -/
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
theorem proper_fixed (N : Subgroup G) [N.Normal] (proper : N ≠ ⊤)
    (n : G) (hn : n ∈ N) : n.val (e 2) = e 2 := by
  let p := n.val (e 2)
  have one : M.re (p.val 2 2) = 1 := proper_overlap v M dim nd N proper n hn
  have off (i j : Fin 3) (ne : i ≠ j) : p.val i j = 0 :=
    finite_off_diagonal M dim nd N (Set.finite_singleton 1)
      (fun m hm => proper_overlap v M dim nd N proper m hm) n hn i j ne
  have pp : p.val * p.val = p.val :=
    congrArg Subtype.val ((n.property (e 2)).symm.trans (congrArg n.val axis_sq))
  have prod := column_product M p.property pp (scalar_entry M p) (local_axis_trace v M n) 2
  apply Subtype.ext
  change p.val = (e 2).val
  rw [e_val]
  ext i j
  by_cases hi : i = 2
  · subst i
    by_cases hj : j = 2
    · subst j
      rw [single_apply_same,scalar_entry M p 2,one,one_smul]
    rw [off 2 j (Ne.symm hj),single_apply_of_col_ne _ _ (Ne.symm hj)]
  have eq := prod i j
  rw [off i 2 hi,zero_mul,one,one_smul] at eq
  rw [single_apply_of_row_ne (Ne.symm hi)]
  exact eq.symm

set_option maxHeartbeats 750000 in
include dim nd in
theorem move_third_to_first : ∃ g : G, g.val (e 2) = origin d S := by
  obtain ⟨P,ha,hb⟩ := initial_plane v M dim nd
  obtain ⟨C,_,_⟩ := P.doubling dim nd ha hb
  let x : Fin 3 → O := ![1,0,0]
  let z : Fin 3 → ℍ[K,P.a,P.b] := ![1,0,0]
  have hz (j : Fin 3) : C.incl (z j) = x j := by fin_cases j <;> simp [x,z,C.incl_one]
  have no : M.norm 1 = 1 := by
    apply smul_left_injective K (one_ne_zero : (1:O) ≠ 0)
    dsimp only
    rw [← M.norm_eq,star_one,mul_one,one_smul]
  have rz : M.norm 0 = 0 := by simpa using M.norm_smul 0 0
  have length : columnLength M W x = 1 := by
    simp [columnLength,Fin.sum_univ_three,x,weights,no,rz]
  have len : columnLength M W x ≠ 0 := length.trans_ne one_ne_zero
  have eq : projector M W x = (origin d S).val := by
    ext i j
    rw [projector,Matrix.of_apply,length]
    fin_cases i <;> fin_cases j <;> simp [weights,x,origin,Double.first]
  obtain ⟨y,ny⟩ := local_lengths v C M P.model ha hb _ (div_ne_zero d.ne_zero len)
  obtain ⟨u,hu⟩ := Local.axis_to_projector (d := d) (S := S) P.model C M x z hz len y ny
  exact ⟨C.subgroup P.model d S u,Subtype.ext (hu.trans eq)⟩

end
end ACSP.Cayley.Double.Corner

