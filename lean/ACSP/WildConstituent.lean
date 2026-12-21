import ACSP.NormalizedSatakePolynomial
import ACSP.ComplexFactorTransfer

/-! # Galois representations of complex constituents at an odd division place

Only the restriction of the local parameter to wild inertia is used.
One global representation has the prescribed polynomials at spherical
places and the prescribed wild traces. Positive depth is compared locally,
independently of automorphic occurrence. -/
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


/-- The wild part of a local Langlands parameter, in a choice of basis. -/
abbrev WildParameter (v : Pl) (D : Type) [NormedDivisionRing D] :=
  ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E],
    (Dˣ →* E ≃ₗ[ℂ] E) → wild (v.adicCompletion F) →* GL (Fin 2) ℂ

variable (φ : WildParameter r.v D) (e : K₂ ≃+* ℂ)

/-- The two local comparisons required of the global attachment.
The division factor is specified only when it occurs in the constituent. -/
def WildConstituent : Prop :=
  ∀ (W : Submodule ℂ (L.H → ℂ)) (c : ComplexConstituent J.points.diagonal.range W),
    let σ := Shear.restrict (regular L.H ℂ) W c.stable
    Admissible σ →
    ∀ χ : 𝔸ᶠ[F]ˣ →* ℂˣ, IsLocallyConstant χ → (Set.range χ).Finite →
    (∀ u : Fˣ, χ ((data F).δ u) = 1) →
    (∀ u x, σ (J.points.scalar u) x = (χ u).val • x) →
    ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
      (τ : Dˣ →* E ≃ₗ[ℂ] E), Smooth τ → (∀ V, Stable τ V → V ≠ ⊥ → V = ⊤) →
      IsTensorFactor r.factor σ τ →
      ∃ ρ : Galois F →* GL (Fin 2) K₂,
        (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
        (∀ v : Pl, v ≠ r.v → AwayFromTwo v →
          ∀ P, NormalizedSatake Z.norms σ v P → (R).inertia v ≤ ρ.ker ∧
            (ρ ((R).frob v)).val.charpoly.map e.toRingHom = P) ∧
        ∀ w : wild (r.v.adicCompletion F), (φ τ w).val.trace =
          e (ρ ((R).decomposition r.v w.val)).val.trace

variable [StarRing D] [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D)

/-- Only the positive-depth direction of preservation of depth. -/
def PositiveDepthComparison : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (τ : Dˣ →* E ≃ₗ[ℂ] E), Smooth τ → (∀ V, Stable τ V → V ≠ ⊥ → V = ⊤) →
    ∀ d : ℚ, 0 < d → IsLeast (depthSet C τ) d → WildUpperBreak (φ τ) d

set_option maxHeartbeats 3300000 in
theorem WildConstituent.complex [ProperSpace D] [IsUltrametricDist D]
    (hd : B.definite) (law : B.NormTheorem) (norm : ∀ x, ‖x‖ = C.absolute x)
    (attach : WildConstituent (r := r) J φ e)
    (depth : PositiveDepthComparison (r := r) φ C) :
    ComplexGalois J.points r e := by
  intro W c χ sm fc rat sc moved
  obtain ⟨d,hd',_,f,mem,y,move⟩ := moved
  have nf : f ≠ 0 := by
    rintro rfl
    exact move rfl
  let σ := Shear.restrict (regular L.H ℂ) W c.stable
  let M : Occurrence J.points.diagonal.range σ :=
    ⟨W,c.stable,c.left,c.smooth,LinearMap.id,Function.surjective_id,fun _ _ => rfl⟩
  have sn := M.smooth_target
  have ad := M.admissible (fun U => J.points.finite_at_level J.compact_normOne hd law U r.v)
  have ir := restrict_simple c.stable c.simple

  let x : W := ⟨f,mem⟩
  have nx : x ≠ 0 := fun e => nf (congrArg Subtype.val e)
  obtain ⟨E,nt,τ,snτ,adτ,irτ,_,fac⟩ := r.exists_factor σ sn ad ir nx
  have : FiniteDimensional ℂ E := division_finite snτ adτ irτ

  have central (u) (z : W) : σ (J.points.scalar u) z = (χ u).val • z :=
    Subtype.ext (funext (sc _ z.property u))
  obtain ⟨ρ,ct,split,tr⟩ := attach W c ad χ sm fc rat central (E := ↥E) τ snτ irτ fac
  refine ⟨ρ,ct,fun v ne odd => SphericalFrobenius.hecke J odd
    (NormalizedSatake.frobenius J c sn ad odd (split v ne odd)),?_⟩
  intro tame
  obtain ⟨n,pos,least⟩ := form_positive_depth (r := r) C norm c mem nf hd' move
  rw [form_depth_eq (r := r) C c mem nf,global_depth_set C ir fac] at least
  obtain ⟨w,bad⟩ := (depth (E := ↥E) τ snτ irτ _ (by positivity) least).detect
  have kill : ρ ((R).decomposition r.v w.val) = 1 :=
    MonoidHom.mem_ker.mp (tame ⟨w.val,w.property,rfl⟩)
  exfalso
  apply bad
  rw [tr,kill,Units.val_one,Matrix.trace_one,Fintype.card_fin,Nat.cast_ofNat,map_ofNat]

end
end ACSP.LocalGroups
