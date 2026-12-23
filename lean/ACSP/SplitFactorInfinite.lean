import ACSP.SplitConstituentLine

/-! # No finite-dimensional split factor in an infinite definite constituent -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles
open Hermitian Hermitian.QuaternionModel Weil Picard Sp.Line
open Arithmetic Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.SplitReduction
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
    {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z)
local notation "K" => v.adicCompletion F
local notation "Spl" => B.completed v ≃ₐ[v.adicCompletion F] Matrix (Fin 2) (Fin 2) (v.adicCompletion F)

variable {W : Submodule ℂ (L.H → ℂ)} (c : ComplexConstituent J.points.diagonal.range W)
    (ad : Admissible (Shear.restrict (regular L.H ℂ) W c.stable))
    {E : Type} [NontriviallyNormedField E] [CharZero E]

include ad in
theorem infiniteAtSplit (p : LocalGroups.Split Z.norms E)
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] (τ : L.G p.v →* Y ≃ₗ[ℂ] Y)
    (sm : Smooth τ)
    (fac : IsTensorFactor (L.factor p.v) (Shear.restrict (regular L.H ℂ) W c.stable) τ) :
    ¬ FiniteDimensional ℂ Y := by
  intro fin
  apply c.nonabelian ad Z.norms.ν
  have ct : Continuous (n : E → SL E) := by
    apply IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_id
  have kill := split_kernel (e := p.chart.toMonoidHom) (i := SpecialLinearGroup.toGL)
    (smooth_open_kernel sm) (p.chart.continuous.comp (SpecialLinearGroup.continuous_toGL.comp ct))
  intro u hu
  apply MonoidHom.mem_ker.mpr
  refine c.trivial_of_split (split_approximation J p) ?_ ⟨u,hu⟩
  intro g
  apply LinearEquiv.ext
  intro x
  have trivial (y : Y) : τ (p.chart (SpecialLinearGroup.toGL g)) y = (1:ℂ) • y := by
    rw [one_smul,show τ (p.chart (SpecialLinearGroup.toGL g)) = 1 from kill g]
    rfl
  exact (IsTensorFactor.scalar_on_factor _ _ _ fac _ 1 trivial x).trans (one_smul ℂ x)

include ad in
theorem splitTransfer.infinite {π : GLFactor v} (ns : ¬ B.divisionAt v)
    (h : splitTransfer J (Shear.restrict (regular L.H ℂ) W c.stable) π) :
    ¬ FiniteDimensional ℂ π.V := by
  obtain ⟨δ,adj⟩ := SplitReduction.splitting ns
  obtain ⟨δ',fac⟩ := h ⟨δ⟩
  exact infiniteAtSplit J c ad (splitChart J δ adj)
    (π.act.comp (chart J δ').toMulEquiv.toMonoidHom)
    (fun x => (π.smooth x).comp_continuous (chart J δ').continuous) fac

end
end ACSP.LocalGroups
