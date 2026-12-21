import ACSP.LocalGlobalTypes
import ACSP.InertialTransfer

/-! # Finite central character of a complex definite constituent -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
open QuadraticForms Weil HeightOneSpectrum
local notation "K₂" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
open OddDivision Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero


open Arithmetic
variable {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z)


set_option maxHeartbeats 3200000

theorem constituent_character (hd : B.definite) (law : B.NormTheorem) (v : Pl)
    (W : Submodule ℂ (L.H → ℂ)) (c : ComplexConstituent J.points.diagonal.range W)
    (ad : Admissible (Shear.restrict (regular L.H ℂ) W c.stable)) :
    ∃ χ : 𝔸ᶠ[F]ˣ →* ℂˣ, IsLocallyConstant χ ∧ (Set.range χ).Finite ∧
      (∀ u : Fˣ, χ ((data F).δ u) = 1) ∧
      ∀ u x, Shear.restrict (regular L.H ℂ) W c.stable (J.points.scalar u) x = (χ u).val • x := by
  let π := Shear.restrict (regular L.H ℂ) W c.stable
  let O : Occurrence J.points.diagonal.range π :=
    ⟨W,c.stable,c.left,c.smooth,LinearMap.id,Function.surjective_id,fun _ _ => rfl⟩
  let Y : L.Box := ⟨L.K,fun q => isCompact_iff_compactSpace.mpr (L.compact q),
    Eventually.of_forall (fun _ => rfl)⟩
  let dataClass : ClassData J.points.diagonal.range := ⟨squareFactors_range B J.points.diagonal,
    fun U => J.points.finite_at_level J.compact_normOne hd law U v,Y.level,Y.level_compact⟩
  let M := O.realization dataClass (RingEquiv.refl ℂ)
  have : Nontrivial W := by
    by_contra! hs
    exact c.infinite (by infer_instance)
  have : LocallyCompactSpace L.H := Y.level_compact.locallyCompactSpace_of_mem_nhds_of_group
    (Y.level.isOpen.mem_nhds Y.level.one_mem)
  obtain ⟨x,nx⟩ := exists_ne (0 : W)
  have near : ∀ᶠ g in 𝓝 (1 : L.H), π g x = x := by
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (O.smooth_target x) 1] with g hg
    exact hg.trans (by simp)
  obtain ⟨U,cp,fix⟩ := compact_level near
  have := ad U cp
  have fixed : ∃ y ∈ fixedSpace π U.toSubgroup, y ≠ 0 := ⟨x,fun _ h => fix h,nx⟩
  have central (u) : ∃ a : ℂˣ, ∀ x, π (J.points.scalar u) x = a.val • x := by
    obtain ⟨a,h⟩ := local_schur π (restrict_simple c.stable c.simple) fixed
      (π (J.points.scalar u)).toLinearMap (fun g y => by
        change π g (π (J.points.scalar u) y) = π (J.points.scalar u) (π g y)
        rw [← LinearEquiv.mul_apply,← LinearEquiv.mul_apply,← map_mul,← map_mul,
          Subgroup.mem_center_iff.mp (J.points.central ⟨u,rfl⟩) g])
    have nz : a ≠ 0 := by
      intro z
      apply nx
      apply (π (J.points.scalar u)).injective
      exact (h x).trans (by rw [z,zero_smul,map_zero])
    exact ⟨Units.mk0 a nz,h⟩
  obtain ⟨χ⟩ := M.character J.points.scalar J.points.scalar_continuous central
  refine ⟨χ.χ,χ.smooth,χ.finite,fun u => χ.trivial _ ⟨scalarUnits F A u,
    (J.points.scalars.rational u).symm⟩,?_⟩
  intro u y
  apply M.inj
  funext a
  rw [M.right,χ.scalar,map_smulₛₗ,Pi.smul_apply]
  rfl

end
end ACSP.LocalGroups
