import ACSP.HurwitzBinarySubspace

/-! # Binary characters with the degree eigenvalues, modulo fixed characters -/
namespace ACSP.Hurwitz.Hecke
open Words FiniteModel ACSP.Hurwitz.Arithmetic.ResiduePencil groupCohomology
open LevelSpace CentralRestriction
noncomputable section
variable {k G : Type} [Field k] [CharP k 2] [Group G] {N : Subgroup H} [N.Normal]
    (R : Reduction N G) (t : k) (root : t^2+t+1 = 0)
set_option maxHeartbeats 2800000

open Module CubicDescent
def binary : Submodule F (Characters N) where
  carrier := {a | Eigen R t root (fun n : N => a (.ofMul n))}
  zero_mem' := by intro U ft s inside φ ok n; simp
  add_mem' := by
    intro a b ha hb U ft s inside φ ok n
    simp only [AddMonoidHom.add_apply,Finset.sum_add_distrib,nsmul_add]
    exact congrArg₂ (· + ·) (ha U s inside φ ok n) (hb U s inside φ ok n)
  smul_mem' := by
    intro b a ha U ft s inside φ ok n
    simp only [AddMonoidHom.smul_apply,← Finset.smul_sum,smul_comm (Fintype.card (H ⧸ U)) b]
    exact congrArg (b • ·) (ha U s inside φ ok n)

variable {V : Rep.{0} k H} [FiniteDimensional k V] [FiniteDimensional F (Characters N)]

omit [N.Normal] [FiniteDimensional k V] [FiniteDimensional F (Characters N)] in
theorem binary_mem {f : N → V} (eig : Eigen R t root f) (a : Characters N)
    (ha : ∃ l : V →+ F, ∀ n : N, a (.ofMul n) = l (f n)) : a ∈ binary R t root := by
  obtain ⟨l,hl⟩ := ha
  change Eigen R t root (fun n : N => a (.ofMul n))
  simp_rw [hl]
  exact eig.map R t root l

theorem eigen_total (f : N → V) (hf : f ∈ equivariant V N)
    (eig : Eigen R t root f) (sp : Submodule.span k (Set.range f) = ⊤)
    (z : H) (nz : t ≠ 0) (ne : t ≠ 1) (scalar : ∀ v : V, V.ρ z v = t • v) :
    2 * finrank k V ≤ finrank F (binary R t root) := by
  have h := subspace_bound f hf.1 ⊥ _ (binary_mem R t root eig) Set.univ (by
    intro a ha x _
    rw [show a = 0 from ha]
    rfl) t nz ne (fun x _ => ⟨conjugate N z x,Set.mem_univ _,(hf.2 z x).trans (scalar _)⟩)
  rw [Set.image_univ,sp,finrank_top] at h
  exact h.trans (Submodule.finrank_map_le _ _)

theorem eigen_modulo_fixed (f : N → V) (hf : f ∈ equivariant V N)
    (eig : Eigen R t root f)
    (sp : Submodule.span k (Set.range f) = ⊤)
    (z : H) (nz : t ≠ 0) (ne : t ≠ 1) (scalar : ∀ v : V, V.ρ z v = t • v)
    (J : Subgroup H) [J.Normal] (moves : ∃ g ∈ J, ∃ v, V.ρ g v ≠ v)
    (large : ∀ U, stable V U → U ≠ ⊥ → finrank k V - 1 ≤ finrank k U)
    (C : Submodule F (Characters N))
    (fixed : ∀ a ∈ C, ∀ g ∈ J, ∀ x : N, a (.ofMul (conjugate N g x)) = a (.ofMul x)) :
    2 * (finrank k V - 1) ≤ finrank F ((binary R t root).map C.mkQ) := by
  let s : Set N := {n | ∃ g ∈ J, ∃ x : N, n * x = conjugate N g x}
  have closed (l : H) (n : N) (hn : n ∈ s) : conjugate N l n ∈ s := by
    obtain ⟨g,hg,x,e⟩ := hn
    refine ⟨_,Subgroup.Normal.conj_mem (inferInstance : J.Normal) g hg l,conjugate N l x,?_⟩
    apply Subtype.ext
    have e' : n.val * x.val = g*x.val*g⁻¹ := congrArg Subtype.val e
    change l*n.val*l⁻¹*(l*x.val*l⁻¹) = l*g*l⁻¹*(l*x.val*l⁻¹)*(l*g*l⁻¹)⁻¹
    calc
      _ = l*(n.val*x.val)*l⁻¹ := by group
      _ = _ := by rw [e']; group
  have zero (a : Characters N) (ha : a ∈ C) (n : N) (hn : n ∈ s) : a (.ofMul n) = 0 := by
    obtain ⟨g,hg,x,e⟩ := hn
    have eq : a (.ofMul n) + a (.ofMul x) = a (.ofMul x) := by
      rw [← map_add]
      change a (.ofMul (n*x)) = _
      rw [e,fixed a ha g hg x]
    exact add_right_cancel (eq.trans (zero_add _).symm)
  have pos : Submodule.span k (f '' s) ≠ ⊥ := by
    intro bot
    obtain ⟨g,hg,v,hv⟩ := moves
    apply hv
    suffices V.ρ g = LinearMap.id by rw [this]; rfl
    apply LinearMap.ext_on sp
    rintro _ ⟨x,rfl⟩
    let n := conjugate N g x * x⁻¹
    have e : n*x = conjugate N g x := inv_mul_cancel_right _ _
    have hn : n ∈ s := ⟨g,hg,x,e⟩
    have fn : f n ∈ Submodule.span k (f '' s) := Submodule.subset_span ⟨n,hn,rfl⟩
    rw [bot] at fn
    rw [← hf.2,← e,hf.1,show f n = 0 from fn,zero_add]
    rfl
  exact (Nat.mul_le_mul_left 2 (large _ (span_stable f hf.2 s closed) pos)).trans
    (subspace_bound f hf.1 C _ (binary_mem R t root eig) s zero t nz ne fun x hx =>
      ⟨_,closed z x hx,(hf.2 z x).trans (scalar _)⟩)


end
end ACSP.Hurwitz.Hecke
