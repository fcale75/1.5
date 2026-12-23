import ACSP.CurveRegularCoordinates

/-! # Restricting a nonzero endomorphism to a principal open of the affine cubic -/
namespace ACSP.Inversion.ProjectivePair.Cech.CubicAffine
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit LocalFrameMap RationalValue
open HamiltonCurve Filter
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {X : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)}
    {c : Points k → (Spec (CommRingCat.of k) ⟶ X)}
    (H : CubicAffine p c) (rat : ∀ P, c P ≫ p = 𝟙 _)
set_option maxHeartbeats 1900000

variable {f : AddMonoid.End (Points k)} {g : X ⟶ X}
    (acts : ∀ P, c P ≫ g = c (f P))
include acts

omit [CharP k 2] in
theorem open_at_image (P : Points k) :
    origin (c P) ∈ g ⁻¹ᵁ H.A ↔ origin (c (f P)) ∈ H.A := by
  rw [← acts]
  rfl

omit [CharP k 2] in
theorem basic_domain (nz : f ≠ 0) :
    ∃ (s : Γ(X,H.A)) (x y : k) (e : (E k).toAffine.Nonsingular x y),
      X.basicOpen s ≤ g ⁻¹ᵁ H.A ∧ value (c (.some x y e)) (H.on x y e) s ≠ 0 := by
  obtain ⟨P,hp⟩ : ∃ P, f P ≠ 0 := by
    by_contra! h
    exact nz (AddMonoidHom.ext h)
  have mem : origin (c P) ∈ g ⁻¹ᵁ H.A := by
    rw [H.open_at_image acts]
    cases eq : f P with
    | zero => exact (hp eq).elim
    | some => exact H.on _ _ _
  cases P with
  | zero => exact (hp (map_zero f)).elim
  | some x y e =>
    obtain ⟨s,le,h⟩ := H.aff.exists_basicOpen_le (V := g ⁻¹ᵁ H.A) ⟨_,mem⟩ (H.on x y e)
    exact ⟨s,x,y,e,le,fun z => (RationalValue.basic _ (H.on x y e) s).mpr z h⟩

omit [CharP k 2] in
theorem pull_x (s : Γ(X,H.A)) (le : X.basicOpen s ≤ g ⁻¹ᵁ H.A) :
    ∃ (n : ℕ) (w : Γ(X,H.A)), ∀ P (m : origin (c P) ∈ H.A),
      value (c P) m s ≠ 0 → Abscissa.den (f P) = 1 ∧
        value (c P) m w = Abscissa.num (f P) * value (c P) m (s^n) := by
  let b := X.presheaf.map (homOfLE le).op (g.app H.A H.xCoord)
  obtain ⟨n,w,eq⟩ := exists_eq_pow_mul_of_isAffineOpen X H.A H.aff s b
  refine ⟨n,w,fun P m nz => ?_⟩
  have h : origin (c P) ∈ X.basicOpen s :=
    by_contra fun bad => nz ((RationalValue.basic _ m s).mp bad)
  have q := (H.open_at_image acts P).mp (le h)
  obtain ⟨one,x⟩ := H.affine_point _ q
  refine ⟨one,?_⟩
  let r := X.presheaf.map (homOfLE (X.basicOpen_le s)).op
  have z : r w = r s ^ n * b := eq
  have t := congrArg (value (c P) h) z
  unfold r b at t
  rw [restrict_value,map_mul,map_pow,restrict_value,restrict_value,
    pull_value g _ _ (acts P) _ q,x,mul_comm] at t
  rw [map_pow]
  exact t

end
end ACSP.Inversion.ProjectivePair.Cech.CubicAffine
