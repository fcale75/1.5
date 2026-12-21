import ACSP.ComplexEulerLevel
import ACSP.DivisionAdmissibleFinite
import ACSP.DivisionNormalizedLevel
import ACSP.SplitTwistFactor
import ACSP.TwoDimensionalUnits
import ACSP.FiniteAutomorphic

/-! # Complex transfer and the local depth theorem imply the comparison at every level

The relation below is a parameter for the restriction to inertia of local
Jacquet–Langlands followed by local Langlands. Both comparison assertions
must use the same relation. Neither assertion uses a level or an eigenform. -/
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

open LocalInertia

structure DivisionCorrespondence (v : HeightOneSpectrum (𝓞 F)) (D : Type)
    [NormedDivisionRing D] where
  corresponds : ∀ {E : Type} [AddCommGroup E] [Module ℂ E],
    (Dˣ →* E ≃ₗ[ℂ] E) → InertialData (v.adicCompletion F) → Prop

variable [StarRing D] [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D)
    (recD : DivisionCorrespondence r.v D)

/-- Positive depth case of the depth comparison, in integral level conventions. -/
def preservesDivisionDepth : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (τ : Dˣ →* E ≃ₗ[ℂ] E), Smooth τ → (∀ W, Stable τ W → W ≠ ⊥ → W = ⊤) →
    2 < Module.finrank ℂ E → ∀ T, recD.corresponds τ T →
    ∀ n : ℕ, 0 < n → IsLeast (divisionLevels C τ) n →
      WildUpperBreak T.wildAction ((n:ℚ)/2)

/-- Complex global transfer for the constituents needed in the odd case. -/
def factorTransfer (S : Set (HeckeDataAt r.v)) : Prop :=
  ∀ (W : Submodule ℂ (L.H → ℂ)) (c : ComplexConstituent J.points.diagonal.range W),
    let σ := Shear.restrict (regular L.H ℂ) W c.stable
    Admissible σ →
    ∀ χ : 𝔸ᶠ[F]ˣ →* ℂˣ, IsLocallyConstant χ → (Set.range χ).Finite →
    (∀ u : Fˣ, χ ((data F).δ u) = 1) →
    (∀ u x, σ (J.points.scalar u) x = (χ u).val • x) →
    ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
      (τ : Dˣ →* E ≃ₗ[ℂ] E), Smooth τ → (∀ V, Stable τ V → V ≠ ⊥ → V = ⊤) →
      2 < Module.finrank ℂ E → IsTensorFactor r.factor σ τ →
      ∃ h ∈ S, recD.corresponds τ h.localData ∧
        ∀ v : HeightOneSpectrum (𝓞 F), v ≠ r.v → AwayFromTwo v → h.splitEuler σ Z.norms v

set_option maxHeartbeats 3500000 in
theorem factorTransfer.at_level [ProperSpace D] [IsUltrametricDist D] [NormedStarGroup D]
    (hd : B.definite) (law : B.NormTheorem)
    (one : ∀ x, r.localNorm Z.norms x = 1 → C.normUnits x = 1)
    {p₀ : ℕ} (odd : Odd p₀) (small : ‖(p₀:D)‖ < 1)
    {S : Set (HeckeDataAt r.v)} (transfer : factorTransfer (r := r) J recD S)
    (preserve : preservesDivisionDepth (r := r) C recD) :
    depthTransferAtLevel (r := r) C J.points S := by
  intro U cp fin f nf fix W c full χ sm fc rat sc moved a eigen
  let σ := Shear.restrict (regular L.H ℂ) W c.stable
  let M : Occurrence J.points.diagonal.range σ :=
    ⟨W,c.stable,c.left,c.smooth,LinearMap.id,Function.surjective_id,fun _ _ => rfl⟩
  have sn := M.smooth_target
  have ad := M.admissible (fun U => J.points.finite_at_level J.compact_normOne hd law U r.v)
  have ir := restrict_simple c.stable c.simple
  have mem : f ∈ W := (generator (regular L.H ℂ) f).property
  let x : W := ⟨f,mem⟩
  have nx : x ≠ 0 := fun e => nf (congrArg Subtype.val e)
  obtain ⟨E,nt,τ,snτ,adτ,irτ,_,fac⟩ := r.exists_factor σ sn ad ir nx
  have : FiniteDimensional ℂ E := division_finite snτ adτ irτ
  have large : 2 < Module.finrank ℂ E := by
    by_contra! dim
    obtain ⟨d,hd',nd,y,move⟩ := moved
    have e := principal_trivial (k := ℂ) (V := ↥E) C τ
      (smooth_open_kernel (A := Dˣ) (K := ℂ) (X := ↥E) (π := τ) snτ)
      dim odd small hd' (one _ nd)
    have act := IsTensorFactor.scalar_on_factor (E := ↥E) (K := ℂ) (X := ↥W) r.factor σ τ fac d 1
      (fun z => by rw [e,one_smul]; rfl) x
    rw [one_smul] at act
    exact move (congrFun (congrArg Subtype.val act) y)
  have central (u) (z : W) : σ (J.points.scalar u) z = (χ u).val • z := by
    let T := (regular L.H ℂ (J.points.scalar u)).toLinearMap -
      (χ u).val • (LinearMap.id : Module.End ℂ (L.H → ℂ))
    have sub : cyclic (regular L.H ℂ) f ≤ T.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g,rfl⟩
      apply LinearMap.mem_ker.mpr
      apply sub_eq_zero.mpr
      funext y
      change f (y * J.points.scalar u * g) = (χ u).val * f (y*g)
      rw [mul_assoc,← Subgroup.mem_center_iff.mp (J.points.central ⟨u,rfl⟩) g,← mul_assoc]
      exact sc u (y*g)
    exact Subtype.ext (sub_eq_zero.mp (LinearMap.mem_ker.mp (sub z.property)))
  obtain ⟨h,hs,localData,split⟩ := transfer W c ad χ sm fc rat central (E := ↥E) τ snτ irτ large fac
  refine ⟨h,hs,?_,?_⟩
  · intro δ pos least
    rw [form_depth_eq (r := r) C c mem nf,global_depth_set C ir fac] at least
    obtain ⟨n,l,e⟩ := least_division_level (E := ↥E) C τ least
    have np : 0 < n := Nat.pos_of_ne_zero (fun z => by rw [e,z] at pos; norm_num at pos)
    rw [e]
    exact preserve (E := ↥E) τ snτ irτ large _ localData n np l
  intro q
  exact HeckeDataAt.splitEuler.at_level J c cp q sn ad
    (split q.val q.property.first q.property.odd) mem nf fix sc eigen

end
end ACSP.LocalGroups
