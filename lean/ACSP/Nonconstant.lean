import ACSP.SplitRestriction

/-!
# A nonconstant restriction for Lemma 4.11

Choose one vector moved by an upper unipotent on the first axis.
Apply detection to the difference, then translate the original
vector by the same operator. Its restriction has different values
at the identity and at that unipotent.
-/
namespace ACSP.Sp.Line
open Matrix OddDivision ClassSet
open scoped Matrix
noncomputable section
variable {F k V H T R : Type} [Field F] [Field k] [Group T] [Group R]
    [AddCommGroup V] [Module k V] [AddCommGroup H] [Module k H]
    {π : SL F →* GroupSp (Fin 3) F}

theorem axis_noncentral (h : ActsOnPair 2 π) :
    π (n 1) ∉ Subgroup.center (GroupSp (Fin 3) F) := by
  intro cen
  have e := congrArg (fun g : GroupSp (Fin 3) F =>
    pairAt 2 (act g (basis F (.inl 2))) 0) (Subgroup.mem_center_iff.mp cen (π (weyl F)))
  have eval (g : SL F) (x) : pairAt 2 (act (π g) x) = g.val *ᵥ pairAt 2 x := by rw [h,ite_eq_left rfl]
  simp only [act_mul,eval] at e
  simp [n,weyl,basis,pairAt,mulVec,dotProduct,Fin.sum_univ_two] at e

def restriction (τ : T →* V ≃ₗ[k] V) (res : V →ₗ[k] H) : V →ₗ[k] T → H where
  toFun x t := res (τ t x)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

theorem restriction_right (τ : T →* V ≃ₗ[k] V) (res : V →ₗ[k] H) (x : V) (t y : T) :
    restriction τ res (τ y x) t = restriction τ res x (t*y) := by
  change res (τ t (τ y x)) = res (τ (t*y) x)
  rw [map_mul,LinearEquiv.mul_apply]

variable {τ : T →* V ≃ₗ[k] V} {res : V →ₗ[k] H} {σ : R →* V ≃ₗ[k] V}
    {i : SL F →* T} {ρ : GroupSp (Fin 3) F →* V ≃ₗ[k] V}

theorem nonconstant [CharZero F] (h : ActsOnPair 2 π) (first : ∀ g, ρ (π g) = τ (i g))
    (det : DetectTwo τ i σ res) (fixed : ∀ v, (∀ g, ρ g v = v) → v = 0)
    {v : V} (nv : v ≠ 0) :
    ∃ x, restriction τ res x (i (n 1)) ≠ restriction τ res x 1 := by
  have : Group.IsPerfect (GroupSp (Fin 3) F) := Sp.perfect
  have : IsSimpleGroup (GroupSp (Fin 3) F ⧸ Subgroup.center (GroupSp (Fin 3) F)) :=
    Sp.simple
  have moved : ∃ y, τ (i (n 1)) y ≠ y := by
    by_contra! fix
    have kill : ρ (π (n 1)) = 1 := by
      rw [first]
      exact LinearEquiv.ext fix
    exact nv (fixed _ (fun g => by rw [trivial_of_noncentral ρ _ (axis_noncentral h) kill g]; rfl))
  obtain ⟨y,hy⟩ := moved
  obtain ⟨B,eq,_,hit⟩ := det _ (sub_ne_zero.mpr hy)
  rw [map_sub,eq,map_sub] at hit
  refine ⟨B y,?_⟩
  change res (τ (i (n 1)) (B y)) ≠ res (τ 1 (B y))
  rw [map_one]
  exact sub_ne_zero.mp hit

variable [TopologicalSpace T] {Δ : Subgroup T}

theorem finite_values (compact : CompactClasses Δ)
    (sm : ∀ x, IsLocallyConstant (fun t => τ t x))
    (rat : ∀ δ ∈ Δ, ∀ x, res (τ δ x) = res x) (x : V) :
    (Set.range (restriction τ res x)).Finite := by
  obtain ⟨K,cp,cover⟩ := compact
  have : CompactSpace K := isCompact_iff_compactSpace.mp cp
  have lc : IsLocallyConstant (restriction τ res x) := (sm x).comp res
  apply (lc.comp_continuous (continuous_subtype_val (p := fun t => t ∈ K))).range_finite.subset
  rintro _ ⟨t,rfl⟩
  obtain ⟨δ,hδ,y,hy,rfl⟩ := cover t
  refine ⟨⟨y,hy⟩,?_⟩
  change res (τ y x) = res (τ (δ*y) x)
  rw [map_mul,LinearEquiv.mul_apply,rat δ hδ]

end
end ACSP.Sp.Line
