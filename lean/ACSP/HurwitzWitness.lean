import ACSP.CubicDescent
import ACSP.HurwitzRank

/-! # Detection by a single pair of generator values

The lower bounds in Proposition small-ranks need no rank computation.
A cocycle with unequal evaluations on the two generators suffices.
Use commutators with the simple factor to remove congruence characters.
-/
namespace ACSP.Hurwitz.Words
open Module Presentation CentralRestriction groupCohomology CubicDescent
noncomputable section
variable {k : Type} [Field k] {V : Rep.{0} k H} {N : Subgroup H} [N.Normal]

def stable (V : Rep.{0} k H) (U : Submodule k V) :=
  ∀ g : H, ∀ v ∈ U, V.ρ g v ∈ U

theorem span_stable (f : N → V) (eq : ∀ g x, f (conjugate N g x) = V.ρ g (f x))
    (s : Set N) (closed : ∀ g, ∀ x ∈ s, conjugate N g x ∈ s) :
    stable V (Submodule.span k (f '' s)) := by
  intro g
  suffices le : Submodule.span k (f '' s) ≤
      (Submodule.span k (f '' s)).comap (V.ρ g) from fun _ h => le h
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact Submodule.subset_span ⟨_,closed g x hx,eq g x⟩

omit [N.Normal] in
theorem separated (triv : ∀ n : N, ∀ v : V, V.ρ n.val v = v)
    (z : H) (central : ∀ g, z*g*z⁻¹*g⁻¹ ∈ N)
    (t : k) (ne : t ≠ 1) (scalar : ∀ v : V, V.ρ z v = t • v)
    (e : V →ₗ[k] k) (same : ∀ v, e (V.ρ A v) = e (V.ρ B v))
    (c : cocycles₁ V) (diff : e (c A) ≠ e (c B)) :
    ∃ x : N, e (c x.val) ≠ 0 := by
  by_contra! h
  have coc (g l : H) : c (g*l) = V.ρ g (c l) + c g := (mem_cocycles₁_iff _).mp c.property g l
  have d (g : H) : (t-1) * e (c g) = e (V.ρ g (c z)) - e (c z) := by
    have a := congrArg e (coc (comm z central g).val (g*z))
    rw [triv,show (comm z central g).val * (g*z) = z*g by
      change z*g*z⁻¹*g⁻¹*(g*z) = _
      group,coc,coc,scalar,map_add,map_smul,map_add,h,add_zero,map_add,smul_eq_mul] at a
    linear_combination a
  apply diff
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  rw [d,d,same]

theorem witness (triv : ∀ n : N, ∀ v : V, V.ρ n.val v = v)
    (z : H) (central : ∀ g, z*g*z⁻¹*g⁻¹ ∈ N)
    (t : k) (ne : t ≠ 1) (scalar : ∀ v : V, V.ρ z v = t • v)
    (e : V →ₗ[k] k) (same : ∀ v, e (V.ρ A v) = e (V.ρ B v))
    (full : ∀ U, stable V U → (∃ u ∈ U, e u ≠ 0) → U = ⊤)
    (x : Gen → V) (rels : stack V x = 0) (diff : e (x false) ≠ e (x true)) :
    ∃ f : N → V, f ∈ equivariant V N ∧ Submodule.span k (Set.range f) = ⊤ := by
  have m : x ∈ (evaluate V).range := by
    rw [range_evaluate,← stack_kernel]
    exact rels
  obtain ⟨c,rfl⟩ := m
  have h := restrict_cocycle triv c
  let f (n : N) := c n.val
  refine ⟨f,h,full _ ?_ ?_⟩
  · rw [← Set.image_univ]
    exact span_stable f h.2 _ (fun _ _ _ => Set.mem_univ _)
  obtain ⟨n,hn⟩ := separated triv z central t ne scalar e same c diff
  exact ⟨f n,Submodule.subset_span ⟨n,rfl⟩,hn⟩

variable [CharP k 2] [FiniteDimensional k V]
    [FiniteDimensional F (Characters N)]

theorem binary_lower (f : N → V) (hf : f ∈ equivariant V N)
    (sp : Submodule.span k (Set.range f) = ⊤)
    (z : H) (t : k) (nz : t ≠ 0) (ne : t ≠ 1) (scalar : ∀ v : V, V.ρ z v = t • v) :
    2 * finrank k V ≤ finrank F (H1 (Rep.trivial F N F)) := by
  let l : H1 (Rep.trivial F N F) ≃ₗ[F] Characters N :=
    (H1IsoOfIsTrivial (Rep.trivial F N F)).toLinearEquiv
  have h := bound f hf.1 ⊥ Set.univ (by
    intro a ha x _
    rw [show a = 0 from ha]
    rfl) t nz ne (fun x _ => ⟨conjugate N z x,Set.mem_univ _,(hf.2 z x).trans (scalar _)⟩)
  have d := (⊥ : Submodule F (Characters N)).finrank_quotient_add_finrank
  rw [finrank_bot,add_zero] at d
  rw [Set.image_univ,sp,finrank_top,d] at h
  rw [l.finrank_eq]
  exact h

/-- If congruence characters are fixed by a normal subgroup J acting
nontrivially on V, use values on [J,N]. -/
theorem modulo_fixed (f : N → V) (hf : f ∈ equivariant V N)
    (sp : Submodule.span k (Set.range f) = ⊤)
    (z : H) (t : k) (nz : t ≠ 0) (ne : t ≠ 1) (scalar : ∀ v : V, V.ρ z v = t • v)
    (J : Subgroup H) [J.Normal] (moves : ∃ g ∈ J, ∃ v, V.ρ g v ≠ v)
    (large : ∀ U, stable V U → U ≠ ⊥ → finrank k V - 1 ≤ finrank k U)
    (C : Submodule F (Characters N))
    (fixed : ∀ a ∈ C, ∀ g ∈ J, ∀ x : N, a (.ofMul (conjugate N g x)) = a (.ofMul x)) :
    2 * (finrank k V - 1) ≤ finrank F (Characters N ⧸ C) := by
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
    (bound f hf.1 C s zero t nz ne fun x hx =>
      ⟨_,closed z x hx,(hf.2 z x).trans (scalar _)⟩)

/-- The two dimension bounds in Proposition small-ranks from one
solution of the relation equations. Here C is the space of
congruence characters viewed inside Hom(N,F₂). -/
theorem small_ranks (p : ℕ) (dim : 2 * finrank k V = p^3 + 1)
    (triv : ∀ n : N, ∀ v : V, V.ρ n.val v = v)
    (z : H) (central : ∀ g, z*g*z⁻¹*g⁻¹ ∈ N)
    (t : k) (nz : t ≠ 0) (ne : t ≠ 1) (scalar : ∀ v : V, V.ρ z v = t • v)
    (e : V →ₗ[k] k) (same : ∀ v, e (V.ρ A v) = e (V.ρ B v))
    (full : ∀ U, stable V U → (∃ u ∈ U, e u ≠ 0) → U = ⊤)
    (large : ∀ U, stable V U → U ≠ ⊥ → finrank k V - 1 ≤ finrank k U)
    (J : Subgroup H) [J.Normal] (moves : ∃ g ∈ J, ∃ v, V.ρ g v ≠ v)
    (C : Submodule F (Characters N))
    (fixed : ∀ a ∈ C, ∀ g ∈ J, ∀ n : N, a (.ofMul (conjugate N g n)) = a (.ofMul n))
    (x : Gen → V) (rels : stack V x = 0) (diff : e (x false) ≠ e (x true)) :
    p^3 + 1 ≤ finrank F (H1 (Rep.trivial F N F)) ∧
    p^3 - 1 ≤ finrank F (Characters N ⧸ C) := by
  obtain ⟨f,hf,sp⟩ := witness triv z central t ne scalar e same full x rels diff
  have total := binary_lower f hf sp z t nz ne scalar
  have quotient := modulo_fixed f hf sp z t nz ne scalar J moves large C fixed
  rw [dim] at total
  exact ⟨total,le_trans (by omega) quotient⟩

end
end ACSP.Hurwitz.Words
