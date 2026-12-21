import ACSP.Frequency
import ACSP.Generation

/-!
# The choice of one place in Proposition 4.6

At each place use a character of the full shear group and a compact
subgroup chosen as a function of that character. Other places preserve
the resulting eigenvector condition. If there is no simultaneous
eigenvector, a nonzero adelic submodule has no high frequency at one
place. In the application high means rank at least two.
-/
namespace ACSP.Frequency

variable {G k V I : Type*} [Group G] [Field k] [AddCommGroup V] [Module k V]
    (ρ : G →* V ≃ₗ[k] V)

/-- For a local factor P, N is its shear subgroup. -/
theorem local_translate (P N : Subgroup G)
    (split : ∀ g : G, ∃ b : G, ∃ a : P, g = b*a.val ∧ ∀ n : N, Commute b n.val)
    {x y : V} (span : y ∈ Submodule.span k (Set.range (fun g => ρ g x)))
    (χ : N →* kˣ) (occ : Occurs (ρ.comp N.subtype) χ y) :
    ∃ a : P, Occurs (ρ.comp N.subtype) χ (ρ a.val x) := by
  have some : ∃ g, Occurs (ρ.comp N.subtype) χ (ρ g x) := by
    by_contra! all
    have le : Submodule.span k (Set.range (fun g => ρ g x)) ≤
        relations (ρ.comp N.subtype) χ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g,rfl⟩
      apply (Submodule.Quotient.mk_eq_zero _).mp
      exact not_ne_iff.mp (all g)
    exact occ ((Submodule.Quotient.mk_eq_zero _).mpr (le span))
  obtain ⟨g,hg⟩ := some
  obtain ⟨b,a,rfl,comm⟩ := split g
  obtain ⟨f,ne,eq⟩ := (functional _ _ _).mp hg
  rw [map_mul,LinearEquiv.mul_apply] at ne
  refine ⟨a,(functional _ _ _).mpr ⟨f.comp (ρ b).toLinearMap,ne,?_⟩⟩
  intro n v
  change f (ρ b (ρ n.val v)) = (χ n : k) * f (ρ b v)
  rw [← LinearEquiv.mul_apply,← map_mul,(comm n).eq,map_mul,LinearEquiv.mul_apply]
  exact eq n _

def eigenspace {L : Type*} [Group L] (σ : L →* V ≃ₗ[k] V) (χ : L →* kˣ) :
    Submodule k V where
  carrier := {x | Eigen σ χ x}
  zero_mem' := fun g => by simp
  add_mem' := by intro x y hx hy g; rw [map_add,hx g,hy g,smul_add]
  smul_mem' := by intro c x hx g; rw [map_smul,hx g,smul_comm]

theorem eigen_away {L : Type*} [Group L] (j : L →* G) (χ : L →* kˣ)
    {x : V} (eig : Eigen (ρ.comp j) χ x) (a : G) (comm : ∀ g, Commute a (j g)) :
    Eigen (ρ.comp j) χ (ρ a x) := by
  intro g
  change ρ (j g) (ρ a x) = _
  rw [← LinearEquiv.mul_apply,← map_mul,← (comm g).eq,map_mul,LinearEquiv.mul_apply]
  have e : ρ (j g) x = (χ g : k) • x := eig g
  rw [e,map_smul]

structure Places (k : Type*) [Field k] (G I : Type*) [Group G] where
  P : I → Subgroup G
  N : I → Subgroup G
  sub : ∀ i, N i ≤ P i
  split : ∀ i (g : G), ∃ b : G, ∃ a : P i, g = b*a.val ∧ ∀ n : N i, Commute b n.val
  apart : ∀ i j, i ≠ j → ∀ a ∈ P i, ∀ b ∈ N j, Commute a b
  high : ∀ i, (N i →* kˣ) → Prop
  level : ∀ i, (N i →* kˣ) → Subgroup (N i)

variable (D : Places k G I)

def Selected (i : I) (x : V) : Prop :=
  ∃ χ, D.high i χ ∧ Eigen ((ρ.comp (D.N i).subtype).comp (D.level i χ).subtype)
    (χ.comp (D.level i χ).subtype) x

theorem preserved {i j : I} (ne : i ≠ j) {x y : V} (a : D.P i)
    (χ : D.N i →* kˣ)
    (span : y ∈ Submodule.span k (Set.range (fun h : D.level i χ =>
      ρ h.val.val (ρ a.val x)))) (earlier : Selected ρ D j x) : Selected ρ D j y := by
  obtain ⟨ψ,high,eig⟩ := earlier
  let inclusion := (D.N j).subtype.comp (D.level j ψ).subtype
  let char := ψ.comp (D.level j ψ).subtype
  have commute (b : G) (hb : b ∈ D.P i) (g : D.level j ψ) : Commute b (inclusion g) :=
    D.apart i j ne b hb _ g.val.property
  have first := eigen_away ρ inclusion char eig a.val (commute a.val a.property)
  have le : Submodule.span k (Set.range (fun h : D.level i χ =>
      ρ h.val.val (ρ a.val x))) ≤ eigenspace (ρ.comp inclusion) char := by
    apply Submodule.span_le.mpr
    rintro _ ⟨h,rfl⟩
    exact eigen_away ρ inclusion char first _ (commute _ (D.sub i h.val.property))
  exact ⟨ψ,high,le span⟩

/-- The selection argument of Proposition 4.6. If every cyclic submodule
has a high frequency at each place, select the characters one place at
a time, retaining a nonzero vector throughout. -/
theorem one_prime (S : Finset I) (v : V) (nz : v ≠ 0)
    (finite : ∀ i ∈ S, ∀ χ, D.high i χ → ∀ x : V,
      FiniteOrbit ((ρ.comp (D.N i).subtype).comp (D.level i χ).subtype)
        (χ.comp (D.level i χ).subtype) x)
    (excluded : ∀ x : V, (∀ i ∈ S, Selected ρ D i x) → x = 0) :
    ∃ i ∈ S, ∃ W : Submodule k V, W ≠ ⊥ ∧ (∀ g x, x ∈ W → ρ g x ∈ W) ∧
      ∀ y ∈ W, ∀ χ, D.high i χ → ¬ Occurs (ρ.comp (D.N i).subtype) χ y := by
  classical
  by_contra fail
  have step (i : I) (hi : i ∈ S) (x : V) (nx : x ≠ 0) :
      ∃ (a : D.P i) (χ : D.N i →* kˣ), D.high i χ ∧
        Occurs (ρ.comp (D.N i).subtype) χ (ρ a.val x) := by
    let W := Submodule.span k (Set.range (fun g => ρ g x))
    have wx : x ∈ W := Submodule.subset_span ⟨1,by simp⟩
    have wne : W ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨x,wx,nx⟩
    by_contra no
    apply fail
    refine ⟨i,hi,W,wne,Generation.orbit_stable ρ x,?_⟩
    intro y hy χ high occ
    obtain ⟨a,e⟩ := local_translate ρ (D.P i) (D.N i) (D.split i) hy χ occ
    exact no ⟨a,χ,high,e⟩
  have build (T : Finset I) (sub : T ⊆ S) : ∃ x : V, x ≠ 0 ∧ ∀ i ∈ T, Selected ρ D i x := by
    induction T using Finset.induction_on with
    | empty => exact ⟨v,nz,by simp⟩
    | @insert i T out ih =>
      have hi := sub (Finset.mem_insert_self i T)
      obtain ⟨x,nx,hx⟩ := ih ((Finset.subset_insert i T).trans sub)
      obtain ⟨a,χ,hc,occ⟩ := step i hi x nx
      obtain ⟨y,ny,ey,span⟩ := project _ _ (D.level i χ).subtype occ (finite i hi χ hc _)
      refine ⟨y,ny,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|mem
      · exact ⟨χ,hc,ey⟩
      · have ne : i ≠ j := fun e => out (e.symm ▸ mem)
        exact preserved ρ D ne a χ span (hx j mem)
  obtain ⟨x,nx,all⟩ := build S (Finset.Subset.refl S)
  exact nx (excluded x all)

end ACSP.Frequency
