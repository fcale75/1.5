import ACSP.InversionOpenCover
import ACSP.InversionAffineAction
import ACSP.HamiltonCurve

/-! # Inversion on the positive degrees of a finite affine cover -/
namespace ACSP.Inversion.ProjectivePair
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}

/-- The points of the complementary factor map into the odd quotient
of the power of the elliptic curve. Its origin is the only point sent
to zero. -/
theorem only_origin [CharP k 2] {I B : Type} [AddCommGroup B]
    (q : HamiltonCurve.OddIsogeny k I B)
    (pt : (Spec (CommRingCat.of k) ⟶ X) → B)
    (zero : ∀ x, x ≫ p = 𝟙 _ → pt x = 0 → o ∈ Set.range x)
    (neg : ∀ x, x ≫ p = 𝟙 _ → pt (x ≫ s) = -pt x) :
    OnlyOrigin p s o := by
  intro x hx fix
  have e := neg x hx
  rw [fix] at e
  exact zero x hx (q.no_two _ (eq_neg_iff_add_eq_zero.mp e))

structure Atlas (X : Scheme.{0}) (s : X ⟶ X) (o : X) where
  U : X → X.Opens
  I : Finset X
  origin : o ∈ I
  covers : ∀ x, ∃ i ∈ I, x ∈ U i
  affine : ∀ i, IsAffineOpen (U i)
  stable : ∀ i z, s z ∈ U i ↔ z ∈ U i
  unique : ∀ i, o ∈ U i ↔ i = o

variable [IsAffineHom (pullback.diagonal (terminal.from X))]

theorem atlas {σ A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] [CompactSpace X]
    (j : X ⟶ Proj 𝒜) [IsClosedImmersion j] (inv : s ≫ s = 𝟙 X)
    (closed : IsClosed ({o} : Set X)) (fix : s o = o)
    {T : X.Opens} (inside : o ∈ T) :
    ∃ D : Atlas X s o, D.U o ≤ T := by
  obtain ⟨U,I,mem,sub,cover,aff,stable,unique⟩ := finite_cover j s inv closed fix inside
  exact ⟨⟨U,I,mem,cover,aff,stable,unique⟩,sub⟩

variable (D : Atlas X s o) {n : ℕ}

/-- Intersections in degree n+1 involve n+2 distinct members. -/
abbrev Atlas.faces (D : Atlas X s o) (n : ℕ) :=
  {J : Finset X // J ⊆ D.I ∧ J.card = n + 2}

def Atlas.intersection (J : D.faces n) : X.Opens :=
  ⨅ i : J.val, D.U i.val

omit [IsAffineHom (pullback.diagonal (terminal.from X))] in
theorem mem_intersection (J : D.faces n) (x : X) :
    x ∈ D.intersection J ↔ ∀ i ∈ J.val, x ∈ D.U i := by
  change x ∈ ((⨅ i : J.val, D.U i.val : X.Opens) : Set X) ↔ _
  rw [Opens.coe_iInf,Set.mem_iInter]
  exact ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h i i.property⟩

theorem affine_intersection (J : D.faces n) : IsAffineOpen (D.intersection J) := by
  have pos : 0 < J.val.card := by rw [J.property.2]; omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
  have : Nonempty J.val := ⟨⟨i,hi⟩⟩
  exact IsAffineOpen.iInf (fun i : J.val => D.affine i.val)

omit [IsAffineHom (pullback.diagonal (terminal.from X))] in
theorem away (J : D.faces n) : o ∉ D.intersection J := by
  classical
  intro h
  have sub : J.val ⊆ {o} := fun i hi =>
    Finset.mem_singleton.mpr ((D.unique i).mp ((mem_intersection D J o).mp h i hi))
  have le := Finset.card_le_card sub
  rw [Finset.card_singleton,J.property.2] at le
  omega

omit [IsAffineHom (pullback.diagonal (terminal.from X))] in
theorem intersection_stable (J : D.faces n) (z : X) :
    s z ∈ D.intersection J ↔ z ∈ D.intersection J := by
  simp only [mem_intersection,D.stable]

theorem intersection_trace [IsAlgClosed k] [LocallyOfFiniteType p]
    (inv : s ≫ s = 𝟙 X) (only : OnlyOrigin p s o) (J : D.faces n) :
    ∃ σ : Γ(X,D.intersection J) ⟶ Γ(X,D.intersection J),
      Spec.map σ ≫ (affine_intersection D J).fromSpec = (affine_intersection D J).fromSpec ≫ s ∧
      Function.Involutive σ.hom ∧ Free σ.hom ∧ ∃ t, t + σ.hom t = 1 := by
  exact trace inv only (affine_intersection D J) (intersection_stable D J) (away D J)

end
end ACSP.Inversion.ProjectivePair
