import ACSP.QuaternionicHeckeTransfer
import ACSP.GlobalPositiveDepth

/-! # Depth at a division prime can be measured on a single eigenform

The subgroups defined by the reduced norm of u-1 are normal in the
whole adelic group. Within an irreducible constituent it therefore
suffices to test one nonzero form. -/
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


variable [StarRing D] [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D)



def formDepthSet (f : L.H → ℂ) : Set ℚ :=
  {δ | 0 ≤ δ ∧ ∀ u : Dˣ, beyond C δ u → ∀ y, f (y*r.factor.incl u) = f y}

theorem form_depth_eq {W : Submodule ℂ (L.H → ℂ)} (c : ComplexConstituent Γ W)
    {f : L.H → ℂ} (hf : f ∈ W) (nf : f ≠ 0) :
    formDepthSet (r := r) C f =
      depthSet C ((Shear.restrict (regular L.H ℂ) W c.stable).comp r.factor.incl) := by
  let σ := Shear.restrict (regular L.H ℂ) W c.stable
  let x : W := ⟨f,hf⟩
  ext δ
  constructor
  · rintro ⟨pos,fix⟩
    exact ⟨pos,x,fun h => nf (congrArg Subtype.val h),
      fun u hu => Subtype.ext (funext (fix u hu))⟩
  intro h
  refine ⟨h.1,?_⟩
  intro u hu y
  have eq : σ (r.factor.incl u) = 1 :=
    global_trivial_beyond C (restrict_simple c.stable c.simple) h hu
  have fx : σ (r.factor.incl u) x = x := by rw [eq]; rfl
  exact congrFun (congrArg Subtype.val fx) y

theorem form_positive_depth [ProperSpace D] [IsUltrametricDist D]
    (norm : ∀ x, ‖x‖ = C.absolute x)
    {W : Submodule ℂ (L.H → ℂ)} (c : ComplexConstituent Γ W)
    {f : L.H → ℂ} (hf : f ∈ W) (nf : f ≠ 0)
    {a : Dˣ} (ha : a ∈ principalUnits D) {y : L.H} (move : f (y*r.factor.incl a) ≠ f y) :
    ∃ n : ℕ, 0 < n ∧ IsLeast (formDepthSet (r := r) C f) ((n:ℚ)/2) := by
  let σ := Shear.restrict (regular L.H ℂ) W c.stable
  let M : Occurrence Γ σ := ⟨W,c.stable,c.left,c.smooth,LinearMap.id,
    Function.surjective_id,fun _ _ => rfl⟩
  have ne : σ (r.factor.incl a) ≠ 1 := by
    intro e
    have eq : σ (r.factor.incl a) ⟨f,hf⟩ = ⟨f,hf⟩ := by rw [e]; rfl
    exact move (congrFun (congrArg Subtype.val eq) y)
  rw [form_depth_eq C c hf nf]
  exact global_positive_depth C norm r.inc M.smooth_target
    (restrict_simple c.stable c.simple) ha ne

end
end ACSP.LocalGroups
