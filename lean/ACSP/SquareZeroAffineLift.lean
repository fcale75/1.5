import ACSP.SquareZeroCriterion

/-! # Applying the odd lifting argument on affine opens -/
namespace ACSP.Inversion.SquareZero
open AlgebraicGeometry CategoryTheory MonObj ACSP.TwoLines.FiniteKernel
noncomputable section
variable {k R B : Type} [Field k] [CommRing R] [Algebra k R]
    [CommRing B] [Algebra k B] (f : R →ₐ[k] B)
set_option maxHeartbeats 2000000
variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    (i : base k R ⟶ G) (j : base k B ⟶ G) {n : ℕ}
    (eq : j ≫ (𝟙 G)^n = change f ≫ i)

variable {A : Type} [CommRing A] [Algebra k A]

include eq in
theorem chart_power (x : B →ₐ[k] A) :
    change (x.comp f) ≫ i = (change x ≫ j)^n := by
  rw [change_comp,Category.assoc,← eq,← Category.assoc,comp_pow,Category.comp_id]

variable [IsOpenImmersion i.left] [IsOpenImmersion j.left]

omit [GrpObj G] in
theorem return_chart (I : Ideal A) (sq : I^2 = ⊥)
    (z : base k A ⟶ G) (x : B →ₐ[k] A ⧸ I)
    (red : change (Ideal.Quotient.mkₐ k I) ≫ z = change x ≫ j) :
    ∃ u : B →ₐ[k] A, change u ≫ j = z := by
  have sub : Set.range z.left ⊆ Set.range j.left := by
    rintro _ ⟨a,rfl⟩
    obtain ⟨b,rfl⟩ := onto_reduction k I sq a
    exact ⟨(change x).left b,congrArg (fun g : base k (A ⧸ I) ⟶ G => g.left b) red.symm⟩
  let t : base k A ⟶ base k B := Over.homMk (IsOpenImmersion.lift j.left z.left sub)
    (by rw [← Over.w j,← Category.assoc,IsOpenImmersion.lift_fac,Over.w z])
  obtain ⟨u,hu⟩ := (pointEquiv (R := k) (A := B) (B := A)).surjective t
  change change u = t at hu
  refine ⟨u,?_⟩
  rw [hu]
  ext1
  exact IsOpenImmersion.lift_fac j.left z.left sub

variable [CharP k 2] [IsCommMonObj G]

include eq in
theorem lifts_of_odd [Algebra.FormallySmooth k B] (odd : Odd n) : lifts f := by
  intro A _ _ I sq x y hy
  let q := Ideal.Quotient.mkₐ k I
  have compat : change q ≫ change y ≫ i = (change x ≫ j)^n := by
    rw [← Category.assoc,← change_comp,show q.comp y = _ from hy,chart_power f i j eq]
  obtain ⟨v,hv⟩ := Algebra.FormallySmooth.exists_lift I ⟨2,sq⟩ x
  have pre : change q ≫ change v ≫ j = change x ≫ j := by
    rw [← Category.assoc,← change_comp,show q.comp v = _ from hv]
  obtain ⟨z,⟨red,pow⟩,unique⟩ := odd_lift I sq odd _ _ compat ⟨_,pre⟩
  obtain ⟨u,hu⟩ := return_chart j I sq z x red
  refine ⟨u,⟨cancel_chart j ?_,cancel_chart i ?_⟩,?_⟩
  · rw [change_comp,Category.assoc,hu,red]
  · rw [chart_power f i j eq,hu,pow]
  · rintro w ⟨hw,hf⟩
    apply cancel_chart j
    rw [hu]
    apply unique
    constructor
    · rw [← Category.assoc,← change_comp,hw]
    · rw [← chart_power f i j eq,hf]

end
end ACSP.Inversion.SquareZero
