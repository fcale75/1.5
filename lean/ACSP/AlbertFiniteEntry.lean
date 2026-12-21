import ACSP.AlbertDiagonalEntry

/-! # Finite pairings force the off-diagonal coefficients to vanish -/
namespace ACSP.Cayley.Double.Corner
open Matrix Entries Module Hermitian
open scoped Matrix Quaternion
noncomputable section
variable {K O : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [NormedEntries O] [NormedSpace K O] [StarRing O]
    [IsScalarTower K O O] [SMulCommClass K O O] [Nontrivial O] [FiniteDimensional K O]
    {d : Kˣ} {S : ScalarStar K O} (M : Composition K O)
local notation "G" => automorphisms (weights d) S
local notation "J" => space (weights d) S
local notation "e" => (fun i : Fin 3 => (axisIn i 1 : J))
local notation "W" => weights d

omit [CompleteSpace K] in
theorem finite_entry (N : Subgroup G) [N.Normal] {s : Set K} (fin : s.Finite)
    (values : ∀ n ∈ N, M.re ((n.val (e 2)).val 2 2) ∈ s)
    (i j : Fin 3) (ne : i ≠ j) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (B : QuaternionModel K ℍ[K,a,b]) (C : Coordinates K ℍ[K,a,b] O)
    (x : ℍ[K,a,b]) (mem : offIn i j ne (C.incl x) ∈ orbitSpan N) : x = 0 := by
  by_contra nx
  let L : ℍ[K,a,b] →ₗ[K] J := (offIn i j ne).comp C.incl
  have kill (t : J) (ht : t ∈ orbitSpan N) (y : ℍ[K,a,b]) : pairing M t (L y) = 0 := by
    obtain ⟨R,fr,hr⟩ := orbitSpan_finite M N fin values ht mem
    refine QuaternionModel.finite_sandwich ha hb x nx ((pairing M t).comp L) fr ?_ y
    intro u v nu nv
    obtain ⟨h,fix,act⟩ := diagonal_entry (d := d) (S := S) B C i j ne x u v nu nv
    have r := hr h fix
    rw [act] at r
    exact r
  have zero : pairing M (L 1) (L 1) = 0 := by
    refine QuaternionModel.finite_sandwich ha hb x nx ((pairing M (L 1)).comp L)
      (Set.finite_singleton 0) ?_ 1
    intro u v nu nv
    obtain ⟨h,fix,act⟩ := diagonal_entry (d := d) (S := S) B C i j ne x u v nu nv
    change pairing M (L 1) (L (u*x*v)) = 0
    rw [pairing_symm]
    exact kill _ (act ▸ orbitSpan_stable N h fix mem) _
  apply pairing_off_ne (d := d) (S := S) M i j ne
  simpa only [L,LinearMap.comp_apply,C.incl_one] using zero

theorem finite_off_diagonal (dim : finrank K O = 8) (nd : M.Nondegenerate)
    (N : Subgroup G) [N.Normal] {s : Set K} (fin : s.Finite)
    (values : ∀ n ∈ N, M.re ((n.val (e 2)).val 2 2) ∈ s)
    (n : G) (hn : n ∈ N) (i j : Fin 3) (ne : i ≠ j) :
    (n.val (e 2)).val i j = 0 := by
  let z := (n.val (e 2)).val i j
  have rz : M.norm 0 = 0 := by simpa using M.norm_smul 0 0
  obtain ⟨_,_,⟨P,ha,hb,hz,_⟩,_⟩ :=
    M.common_neighbor dim nd z z 1 ⟨0,by rw [rz,sub_self]⟩
  obtain ⟨C,inc,_⟩ := P.doubling dim nd ha hb
  rw [← inc] at hz
  obtain ⟨x,eq⟩ := hz
  have h := orbitSpan_entry N n hn i j ne
  change offIn i j ne z ∈ orbitSpan N at h
  rw [← eq] at h
  have xx := finite_entry M N fin values i j ne ha hb P.model C x h
  exact eq.symm.trans (by rw [xx,map_zero])

end
end ACSP.Cayley.Double.Corner

