import ACSP.DeckPolarCommutator
import ACSP.CurveLiftScalar
import ACSP.DeckCurvePullback

/-! # Polynomial sections on the elliptic curve suffice for the character formula -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Inversion HamiltonCurve Pole
open AlgebraicGeometry CategoryTheory MonObj Inversion.ProjectivePair.Cech
open Inversion.ProjectivePair.Cech.OddCohomology LocalFrameMap
noncomputable section
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {C : Over (Spec (CommRingCat.of k))} [GrpObj C]
    (c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C))
    (B : C.left.Modules) (P : Points k → C.left.Modules)
set_option maxHeartbeats 2000000

def polynomialAction (j : OddIndex) (m : ℕ) : Prop :=
  ∃ ρ : (motions c j).Pair (OddCohomology.bundle B j) →* (Space k m ≃ₗ[k] Space k m),
    (∀ a : kˣ, ∀ z, ρ (Motions.Pair.scalarsIn a) z = a.val • z) ∧
    ∀ g, Pole.Moves g.x.toAdd.val (ρ g)

variable [IsProper C.hom] [AlgebraicGeometry.IsIntegral C.left] [IsCommMonObj C]

theorem curveValues_of_sections (line : locallyFreeOne B) (dual : ∀ x, locallyFreeOne (P x))
    (T : ∀ x, Nonempty (TensorPairing B (P x)
      ((Scheme.Modules.pullback (DeckValue.translate c x)).obj B)))
    (inv : ∀ j, (motions c j).preserves (OddCohomology.bundle B j))
    (act : ∀ (p n : ℕ) [Fact p.Prime] (odd : Odd p),
      polynomialAction c B ⟨p^n,odd.pow⟩ (p^(n+n))) :
    curveValues c P := by
  intro p n inst odd x y hx hy a ha
  let j : OddIndex := ⟨p^n,odd.pow⟩
  obtain ⟨s,hs⟩ := HamiltonCurve.divide_odd (odd.pow (n := n)) x
  change p^n • s = x at hs
  have sx : p^(n+n) • s = 0 := by rw [pow_add,mul_smul,hs,hx]
  have sy : p^(n+n) • y = 0 := by rw [pow_add,mul_smul,hy,smul_zero]
  have mem {z : Points k} (h : p^(n+n) • z = 0) : z ∈ killedBySquare (Points k) j := by
    change (p^n)^2 • z = 0
    rwa [sq,← pow_add]
  let S : PointGroup (Points k) j := .ofAdd ⟨s,mem sx⟩
  let Y : PointGroup (Points k) j := .ofAdd ⟨y,mem sy⟩
  obtain ⟨b,g,h,val,hg,hh,eq⟩ := DeckValue.polar_commutator c line (dual x) j
    (inv j) S Y hs hy (T x).some
  obtain ⟨ρ,scalar,moves⟩ := act p n odd
  have mg := moves g
  have mh := moves h
  rw [hg] at mg
  rw [hh] at mh
  have e : ∀ z, ρ g (ρ h z) = b.val • ρ h (ρ g z) := by
    intro z
    have t := congrArg (fun u => ρ u z) eq
    simp only [map_mul,LinearEquiv.mul_apply,scalar] at t
    exact t
  have ab := (Pole.value_level odd hx hy a).mp ha
  rw [(polynomialSections k p odd).square_pair odd hx hy hs,
    Pole.lift_scalar odd sx sy mg mh e] at ab
  rw [ab]
  exact val

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
