import ACSP.DivisionTestCoefficient

/-! # From a local fixed vector to the quaternionic eigenform

A tame comparison need only produce a nonzero vector in the local factor.
Its image in the constituent provides the invariant form at once. -/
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

variable [StarRing D] [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D)
    (recD : DivisionCorrespondence r.v D)

def tameFixedVectors : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (τ : Dˣ →* E ≃ₗ[ℂ] E), Smooth τ → (∀ W, Stable τ W → W ≠ ⊥ → W = ⊤) →
    2 < Module.finrank ℂ E → ∀ T, recD.corresponds τ T →
    (∀ w, (T.wildAction w).val.trace = 2) →
    ∃ z : E, z ≠ 0 ∧ ∀ d ∈ principalUnits D, τ d z = z

set_option maxHeartbeats 3500000 in
theorem factorTransfer.level_of_tame_test [ProperSpace D] [IsUltrametricDist D] [NormedStarGroup D]
    (hd : B.definite) (law : B.NormTheorem)
    (one : ∀ x, r.localNorm Z.norms x = 1 → C.normUnits x = 1)
    {p₀ : ℕ} (odd : Odd p₀) (small : ‖(p₀:D)‖ < 1)
    {S : Set (HeckeDataAt r.v)} {e : K₂ ≃+* ℂ}
    (transfer : factorTransfer (r := r) J recD S)
    (good : goodAttachment S e)
    (test : ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
      (τ : Dˣ →* E ≃ₗ[ℂ] E), Smooth τ → (∀ V, Stable τ V → V ≠ ⊥ → V = ⊤) →
      2 < Module.finrank ℂ E → ∀ h ∈ S, recD.corresponds τ h.localData →
      ∀ ρ, h.atGood e ρ → (R).wild r.v ≤ ρ.ker →
      ∃ z : E, z ≠ 0 ∧ ∀ d ∈ principalUnits D, τ d z = z) :
    OneLevelGalois J.points r e := by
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
  obtain ⟨ρ,atGood⟩ := good h hs
  refine ⟨ρ,atGood.1,?_,?_⟩
  · intro q
    obtain ⟨ok,tr,cent⟩ := HeckeDataAt.splitEuler.at_level J c cp q sn ad
      (split q.val q.property.first q.property.odd) mem nf fix sc eigen
    obtain ⟨trace,det⟩ := atGood.values ok
    exact ⟨(atGood.2 _ ok).1,trace.trans tr,by rw [det,cent]⟩
  intro tame
  obtain ⟨z,nz,fixed⟩ := test (E := ↥E) τ snτ irτ large h hs localData ρ atGood tame
  obtain ⟨i,_,left,act,_⟩ := fac.summand
  refine ⟨(i z).val,(i z).property,fun eq => nz (left.injective
    ((Subtype.ext eq : i z = 0).trans (map_zero i).symm)),?_⟩
  intro d hd'
  have eq := (act d z).trans (congrArg i (fixed d hd'))
  exact congrFun (congrArg Subtype.val eq)

set_option maxHeartbeats 3500000 in
theorem factorTransfer.tame_level [ProperSpace D] [IsUltrametricDist D] [NormedStarGroup D]
    (hd : B.definite) (law : B.NormTheorem)
    (one : ∀ x, r.localNorm Z.norms x = 1 → C.normUnits x = 1)
    {p₀ : ℕ} (odd : Odd p₀) (small : ‖(p₀:D)‖ < 1)
    {S : Set (HeckeDataAt r.v)} {e : K₂ ≃+* ℂ}
    (transfer : factorTransfer (r := r) J recD S)
    (tameFix : tameFixedVectors (r := r) recD)
    (good : goodAttachment S e) (localMatch : wildCompatibility S e) :
    OneLevelGalois J.points r e := by
  apply factorTransfer.level_of_tame_test (r := r) J C recD hd law one odd small transfer good
  intro E _ _ _ τ sm ir large h hs rel ρ atGood tame
  exact tameFix τ sm ir large _ rel (atGood.tame (localMatch h hs) tame)

theorem coefficientCorrespondence.tame [ProperSpace D] [IsUltrametricDist D]
    (norm : ∀ x, ‖x‖ = C.absolute x) :
    tameFixedVectors (r := r) (coefficientCorrespondence (r := r) C) := by
  intro E _ _ _ τ sm _ _ T rel tr
  exact coefficientCorrespondence.fixed (r := r) C norm sm rel tr

end
end ACSP.LocalGroups
