import ACSP.ComplexSplitEuler

/-! # The Hecke eigenvalue and the central character at every full split prime -/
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


open ClassSet.Neighbor

namespace HeckeDataAt
variable {W : Submodule ℂ (L.H → ℂ)}
    (c : ComplexConstituent J.points.diagonal.range W) {h : HeckeDataAt p}
    (cp : IsCompact (U : Set L.H)) (q : Z.norms.primes U p p)
local notation "σ" => Shear.restrict (regular L.H ℂ) W c.stable

set_option maxHeartbeats 1800000 in
theorem splitEuler.operators (sm : Smooth (σ)) (ad : Admissible (σ))
    (matchAt : h.splitEuler (σ) Z.norms q.val)
    {x : W} (hx : x ∈ fixedSpace (σ) U.toSubgroup) (nx : x ≠ 0) :
    q.val ∈ h.good ∧
    (∑ g ∈ (Norms.operator cp q).S, (σ) g x) = h.a q.val • x ∧
    (σ) (J.points.scalar (Z.norms.ν (Norms.operator cp q).element)) x =
      (h.central q.val).val • x := by
  have irr := restrict_simple c.stable c.simple
  obtain ⟨T⟩ := Norms.borel_at_good sm ad irr cp q ⟨x,hx,nx⟩
  let a := (Standard.exists_uniformizer q.val (F := F)).choose
  let M := q.property.split.some
  let i := Norms.embedGL (N := Z.norms) M
  obtain ⟨good,tr,det⟩ := splitEuler.on_global sm ad irr nx
    (fun g hg => hx _ (q.property.full.incl g hg)) M T matchAt a
    (Standard.exists_uniformizer q.val (F := F)).choose_spec
  refine ⟨good,?_,?_⟩
  · rw [tr]
    exact Norms.trace_at_good cp q T irr hx
  have central (g : L.H) : Commute (i (GeneralLinearGroup.scalar (Fin 2) a)) g := by
    apply central_factor (L.factor q.val)
    intro u
    obtain ⟨w,rfl⟩ := M.chart.surjective u
    exact (central_scalar a w).map M.chart
  rw [J.hecke_scalar cp q,det]
  exact scalar_formula i T irr a central x

set_option maxHeartbeats 1800000 in
theorem splitEuler.at_level (sm : Smooth (σ)) (ad : Admissible (σ))
    (matchAt : h.splitEuler (σ) Z.norms q.val)
    {f : L.H → ℂ} (mem : f ∈ W) (nf : f ≠ 0)
    (fix : ∀ g ∈ U, ∀ y, f (y*g) = f y)
    {χ : 𝔸ᶠ[F]ˣ →* ℂˣ} (sc : ∀ u y, f (y * J.points.scalar u) = (χ u).val * f y)
    {a : Z.norms.primes U p p → ℂ} (eig : levelEigen Z.norms p cp f a) :
    q.val ∈ h.good ∧ h.a q.val = a q ∧
    h.central q.val = χ (Z.norms.ν (Norms.operator cp q).element) := by
  let x : W := ⟨f,mem⟩
  have nx : x ≠ 0 := fun e => nf (congrArg Subtype.val e)
  have hx : x ∈ fixedSpace (σ) U.toSubgroup := fun g hg => Subtype.ext (funext (fix g hg))
  obtain ⟨good,tr,det⟩ := splitEuler.operators J c cp q sm ad matchAt hx nx
  refine ⟨good,smul_left_injective ℂ nx ?_,Units.ext (smul_left_injective ℂ nx ?_)⟩
  · change h.a q.val • x = a q • x
    rw [← tr]
    apply W.subtype_injective
    rw [map_sum,map_smul]
    funext y
    rw [Finset.sum_apply]
    exact eig q y
  change (h.central q.val).val • x = (χ (Z.norms.ν (Norms.operator cp q).element)).val • x
  rw [← det]
  exact Subtype.ext (funext (sc _))

end HeckeDataAt
end
end ACSP.LocalGroups
