import ACSP.SplitConductorComparison
import ACSP.CentralTwistRealization
import ACSP.TameTraceTransfer

/-! # Matching the two central twists at almost every Frobenius

Choose a common compact level fixing one vector and trivializing the
twisting character. Each representative in a good double coset then
contributes the same scalar to the twisted Hecke operator.
-/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel Weil Picard Arithmetic
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {Z : LocalNorms (F := F) L}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
    (J : LocalAlgebras B Z)
    (e : PadicAlgCl 2 ≃+* ℂ)
local notation "K₂" => PadicAlgCl 2
local notation "Rec" => QuadraticForms.quadraticReciprocity F
local notation "Δ" => J.points.diagonal.range
local notation "N" => Z.norms
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
open Sp.Line OddDivision QuadraticForms ClassSet.Neighbor Arithmetic.FiniteIsometries
local notation "nrZ" => J.points.scalar.comp Z.norms.ν
variable {X : Type} [AddCommGroup X] [Module (PadicAlgCl 2) X]
    {σ : L.H →* X ≃ₗ[PadicAlgCl 2] X} {ρ : Galois F →* GL (Fin 2) (PadicAlgCl 2)}
    {p w : HeightOneSpectrum (𝓞 F)}

theorem SphericalComparison.operators
    (sm : Smooth σ) (ad : Admissible σ) (ir : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)
    {U : OpenSubgroup L.H} (cp : IsCompact (U : Set L.H)) (q : (N).primes U p p)
    (cmp : SphericalComparison (N) σ ρ q.val)
    {x : X} (fx : x ∈ fixedSpace σ U.toSubgroup) (nx : x ≠ 0) :
    (∑ g ∈ (Norms.operator cp q).S, σ g x = (ρ ((Rec).frob q.val)).val.trace • x) ∧
    σ ((nrZ) (Norms.operator cp q).element) x =
      (FiniteIdeles.CentralTwist.centralChar ρ ((Rec).frob q.val)).val • x := by
  have sp : ∃ y, y ≠ 0 ∧ ∀ g ∈ L.K q.val, σ ((L.factor q.val).incl g) y = y :=
    ⟨x,nx,fun g hg => fx _ (q.property.full.incl g hg)⟩
  have hp := (SphericalComparison.polynomial sm ad ir q.property.first q.property.odd
    q.property.split sp cmp).2
  have sat := (satake_iff («N» := Z.norms) sm ad ir q.property.first q.property.odd
    q.property.split sp ρ).mpr hp
  exact SatakeAt.operators J cp q ir sat fx

open FiniteIdeles.CentralTwist
variable (χ : L.H →* (PadicAlgCl 2)ˣ)
    (central : ∀ g x, σ ((J.points.scalar.comp Z.norms.ν) g) x = (χ g).val • x)
    (sm : Smooth σ) (ad : Admissible σ) (ir : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)

include central sm ad ir in
theorem central_twist_frobenius [Nontrivial X] (lc : IsLocallyConstant χ)
    (good : ∀ v, v ≠ p → v ≠ w → AwayFromTwo v → SphericalComparison (N) σ ρ v)
    (n : ℕ) (η : Galois F →* GL (Fin 2) K₂)
    (other : ∀ v, v ≠ p → v ≠ w → AwayFromTwo v →
      SphericalComparison (N) (twistBy σ (χ^n)) η v) :
    ∀ᶠ v in cofinite, (η ((Rec).frob v)).val.trace =
      (FiniteIdeles.CentralTwist.twist ρ n ((Rec).frob v)).val.trace := by
  obtain ⟨x,nx⟩ := exists_ne (0 : X)
  have near : ∀ᶠ g in 𝓝 (1 : L.H), σ g x = x ∧ χ g = 1 := by
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (sm x) 1,
      (IsLocallyConstant.iff_eventually_eq _).mp lc 1] with g h k
    exact ⟨h.trans (by simp),k.trans (map_one _)⟩
  have : LocallyCompactSpace L.H := by
    let box : L.Box := ⟨L.K,fun i => isCompact_iff_compactSpace.mpr (L.compact i),
      Eventually.of_forall (fun _ => rfl)⟩
    exact box.level_compact.locallyCompactSpace_of_mem_nhds_of_group
      (box.level.isOpen.mem_nhds box.level.one_mem)
  obtain ⟨U,cp,hu⟩ := compact_level near
  have fx : x ∈ fixedSpace σ U.toSubgroup := fun _ h => (hu h).1
  have triv (g : L.H) (hg : g ∈ U) : χ g = 1 := (hu hg).2
  have lc' : IsLocallyConstant ⇑(χ^n) := lc.comp (fun c => c^n)
  have fy : x ∈ fixedSpace (twistBy σ (χ^n)) U.toSubgroup := by
    intro g hg
    rw [twistBy_apply,MonoidHom.pow_apply,triv g hg,one_pow,Units.val_one,one_smul,fx g hg]
  filter_upwards [Norms.good_cofinite («N» := Z.norms) Z.ordinary cp p p,
    (Set.finite_singleton w).compl_mem_cofinite] with v hv nw
  let q : (N).primes U p p := ⟨v,hv⟩
  obtain ⟨tr,ce⟩ := SphericalComparison.operators J sm ad ir cp q
    (good v q.property.first nw q.property.odd) fx nx
  have tr' := (SphericalComparison.operators J (twistBy_smooth σ _ lc' sm)
    (twistBy_admissible σ _ lc' ad) (twistBy_simple σ _ ir) cp q
    (other v q.property.first nw q.property.odd) fy nx).1
  rw [central] at ce
  have val := smul_left_injective K₂ nx ce
  rw [FiniteIdeles.CentralTwist.twist_trace]
  refine smul_left_injective K₂ nx ?_
  change (η ((Rec).frob q.val)).val.trace • x =
    ((FiniteIdeles.CentralTwist.centralChar ρ ((Rec).frob q.val)).val ^ n *
    (ρ ((Rec).frob q.val)).val.trace) • x
  rw [← tr',mul_smul,← tr,Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro d hd
  obtain ⟨u,hu',a,ha,eq⟩ := mem_doubleCoset.mp ((Norms.operator cp q).inside d hd)
  have hd' : χ d = χ (Norms.operator cp q).element := by
    rw [eq,map_mul,map_mul,triv u hu',triv a ha,one_mul,mul_one]
  rw [twistBy_apply,MonoidHom.pow_apply,Units.val_pow_eq_pow_val,hd',val]

end
end ACSP.LocalGroups
