import ACSP.AbsoluteSpectrum
import ACSP.AdelicNormOne
import ACSP.ComparisonAtLevel

/-!
# The definite quotient from local multiplicative groups

The group H is the restricted product, T the kernel of the product
of local norms in the given coordinates. Rational norm-one points
are obtained from the unitary elements in the original quaternion
algebra. Strong approximation and compactness refer to those points.
-/
namespace ACSP.OddDivision
open Hermitian Hermitian.QuaternionModel Sp ClassSet Matrix LocalGroups
open scoped NumberField NumberField.AdeleRing
noncomputable section
variable {F D K A G T : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Field K] [NormedDivisionRing A] [StarRing A] [Algebra K A]
    [Group G] [TopologicalSpace G] [Group T] [TopologicalSpace T]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {r : Ramified B K A}
    {t : ℕ} [Fact t.Prime]
    {v : (F →ₐ[ℚ] ℚ_[t]) → Hermitian.QuaternionModel.Place B ℚ_[t]}
    {f : PlaneFactors r d v G T}

structure DefiniteProduct (f : PlaneFactors r d v G T) where
  L : LocalGroups (IsDedekindDomain.HeightOneSpectrum (𝓞 F))
  localNorms : LocalGroups.LocalNorms (F := F) L
  points : Points B localNorms.norms
  E : T ≃ₜ* localNorms.norms.ν.ker
  reciprocity : FiniteIdeles.Reciprocity F
  units : FiniteIdeles.Chevalley F
  compact : CompactSpace (T ⧸ (points.rational E).range)
  div : L.Place Aˣ
  over : (r.p : 𝓞 F) ∈ div.v.asIdeal
  atDivision : ∀ u, div.factor.incl (Unitary.toUnits u) = Norms.inclusion E (f.idiv u)
  split : (F →ₐ[ℚ] ℚ_[t]) → LocalGroups.Split localNorms.norms ℚ_[t]
  distinct : ∀ j, (split j).v ≠ div.v
  atSL : ∀ j g, (split j).factor.incl (SpecialLinearGroup.toGL g) = Norms.inclusion E (f.i j g)
  strong : ∀ j, ∀ x ∈ localNorms.norms.ν.ker, (split j).factor.proj x = 1 →
    x ∈ closure (Set.range fun u : unitary D =>
      (split j).factor.outside (points.diagonal (Unitary.toUnits u)))
  comparison : ∀ j (a : ℚ_[t]ˣ) (U : OpenSubgroup L.H) (_ : IsCompact (U : Set L.H)),
    (∀ g, integralGL (PadicInt.subring t) g →
      (split j).factor.incl ((MulAut.conj (SplitCoordinates.dilation a)).symm g) ∈ U) →
    (split j).ComparisonAt reciprocity points.diagonal.range div U

namespace DefiniteProduct
variable (P : DefiniteProduct f)

def base (j : F →ₐ[ℚ] ℚ_[t]) :=
  (P.split j).base P.div (P.distinct j) (e := Norms.inclusion P.E) (i := f.i j) (P.atSL j)

theorem density (j : F →ₐ[ℚ] ℚ_[t]) : (P.base j).StrongAt P.points.diagonal.range := by
  intro x hx h
  refine closure_mono ?_ (P.strong j x hx h)
  rintro _ ⟨u,rfl⟩
  exact ⟨_,⟨⟨_,rfl⟩,(P.points.normOne u).property⟩,rfl⟩

def arithmetic : DefiniteArithmetic f where
  H := P.L.H
  it := (Norms.embedding P.E).isInducing.isTopologicalGroup (Norms.inclusion P.E)
  ν := P.localNorms.norms.ν
  rat := P.points.diagonal
  e := Norms.inclusion P.E
  tests := P.reciprocity.toFrobeniusPlaces.tests
  emb := Norms.embedding P.E
  kernelEq := Norms.range P.E
  compact := by rw [← P.points.rational_range P.E P.div.v]; exact P.compact
  scalars := P.points.scalars
  units := P.units
  contNorm := P.localNorms.norms.continuous
  ontoNorm := P.localNorms.norms.onto
  ratNorm := P.points.rational_norm
  div := P.div.factor
  atDivision := P.atDivision
  contDiv := P.div.inc
  projDiv := P.div.pr
  base := P.base
  strong := P.density
  hecke := by
    intro j a χ U h fin sgn u small norm
    have ord : P.localNorms.norms.StandardAlmostEverywhere := P.localNorms.ordinary
    have good := Norms.good_cofinite ord h.compact (P.split j).v P.div.v
    let C := P.reciprocity.character χ.χ χ.lc χ.trivial
    have trivial : ∀ x ∈ U, (P.split j).factor.proj x = 1 →
        normSign P.localNorms.norms.ν χ.χ x = false := by
      intro x hx pr
      apply h.trivial x hx
      change MulAut.conj (SplitCoordinates.dilation a) ((P.split j).factor.proj x) = 1
      rw [pr,map_one]
    have op : IsOpen (PadicInt.subring t : Set ℚ_[t]) := by
      change IsOpen {x : ℚ_[t] | ‖x‖ ≤ 1}
      simpa [Metric.closedBall] using IsUltrametricDist.isOpen_closedBall (0 : ℚ_[t]) one_ne_zero
    let _ : CompactSpace (PadicInt.subring t) := PadicInt.compactSpace t
    have ram := split_inertia ((P.base j).rescale a) op χ C
    exact P.comparison j a U h.compact h.full (Norms.inclusion P.E) (f.i j)
      (f.idiv u) (Unitary.toUnits u) χ.χ C (P.atSL j) trivial sgn (f.apart u j)
      good ram r.prime r.odd P.over r.decay fin h.division (P.atDivision u) small norm

theorem rational : (P.points.rational P.E).range = P.arithmetic.Δ :=
  P.points.rational_range P.E P.div.v

end DefiniteProduct
end
end ACSP.OddDivision
