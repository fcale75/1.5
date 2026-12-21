import ACSP.AlbertTracePair

/-! # Finite pairings pass from an orbit to its linear span -/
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

def orbitSpan (N : Subgroup G) : Submodule K J :=
  Submodule.span K ((fun g : G => g.val (e 2)) '' (N : Set G))

omit [CompleteSpace K] [FiniteDimensional K O] [Nontrivial O] [CharZero K] in
theorem orbitSpan_stable (N : Subgroup G) [N.Normal] (h : G) (fix : h.val (e 2) = e 2)
    {x : J} (hx : x ∈ orbitSpan N) : h.val x ∈ orbitSpan N := by
  unfold orbitSpan at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,hg,rfl⟩ := hx
    refine Submodule.subset_span ⟨h*g*h⁻¹,Subgroup.Normal.conj_mem (inferInstance : N.Normal) g hg h,?_⟩
    change h.val (g.val (h.val.symm (e 2))) = _
    rw [h.val.symm_apply_eq.mpr fix.symm]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul c _ _ a => rw [map_smul]; exact Submodule.smul_mem _ c a

omit [CompleteSpace K] in
theorem orbitSpan_finite (N : Subgroup G) [N.Normal] {s : Set K} (fin : s.Finite)
    (values : ∀ n ∈ N, M.re ((n.val (e 2)).val 2 2) ∈ s)
    {x y : J} (hx : x ∈ orbitSpan N) (hy : y ∈ orbitSpan N) :
    ∃ R : Set K, R.Finite ∧ ∀ h : G, h.val (e 2) = e 2 → pairing M x (h.val y) ∈ R := by
  unfold orbitSpan at hx hy
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hy
    refine ⟨s,fin,fun h fix => ?_⟩
    let n := a⁻¹*(h*b*h⁻¹)
    have hn : n ∈ N := N.mul_mem (N.inv_mem ha) (Subgroup.Normal.conj_mem (inferInstance : N.Normal) b hb h)
    have eq : a.val (n.val (e 2)) = h.val (b.val (e 2)) := by
      change a.val (a.val.symm (h.val (b.val (h.val.symm (e 2))))) = _
      rw [a.val.apply_symm_apply,h.val.symm_apply_eq.mpr fix.symm]
    rw [← eq,pairing_preserved,pairing_axis]
    exact values n hn
  | zero_left y _ =>
    exact ⟨{0},Set.finite_singleton _,fun h _ => by rw [pairing_symm,map_zero]; rfl⟩
  | zero_right x _ =>
    exact ⟨{0},Set.finite_singleton _,fun h _ => by rw [map_zero,map_zero]; rfl⟩
  | add_left x y z _ _ _ l r =>
    obtain ⟨A,fa,a⟩ := l
    obtain ⟨B,fb,b⟩ := r
    refine ⟨_,fa.image2 (· + ·) fb,fun h u => ⟨_,a h u,_,b h u,?_⟩⟩
    rw [pairing_symm M (x+y),map_add,pairing_symm M x,pairing_symm M y]
  | add_right x y z _ _ _ l r =>
    obtain ⟨A,fa,a⟩ := l
    obtain ⟨B,fb,b⟩ := r
    refine ⟨_,fa.image2 (· + ·) fb,fun h u => ⟨_,a h u,_,b h u,?_⟩⟩
    rw [map_add,map_add]
  | smul_left c x y _ _ l =>
    obtain ⟨A,fa,a⟩ := l
    refine ⟨_,fa.image (c * ·),fun h u => ⟨_,a h u,?_⟩⟩
    rw [pairing_symm M (c • x),map_smul,pairing_symm M x,smul_eq_mul]
  | smul_right c x y _ _ l =>
    obtain ⟨A,fa,a⟩ := l
    refine ⟨_,fa.image (c * ·),fun h u => ⟨_,a h u,?_⟩⟩
    rw [map_smul,map_smul,smul_eq_mul]

end
end ACSP.Cayley.Double.Corner

