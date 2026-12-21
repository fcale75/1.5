import ACSP.TameQuotientAttachment

/-! # Odd ramification using prime tests only on the relevant constituents

No parameter at the division place occurs in the hypothesis. The usual
comparison with wild inertia and preservation of depth imply these tests. -/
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


open Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.AtOdd

variable {X : Type} [AddCommGroup X] [Module ℂ X] {σ : L.H →* X ≃ₗ[ℂ] X}
    {e : K₂ ≃+* ℂ} {ρ π : Galois F →* GL (Fin 2) K₂}




def MovingPrimeTests (r : L.Place Dˣ) (e : K₂ ≃+* ℂ) : Prop :=
  ∀ (W : Submodule ℂ (L.H → ℂ)) (c : ComplexConstituent J.points.diagonal.range W),
    let σ := Shear.restrict (regular L.H ℂ) W c.stable
    Admissible σ →
    ∀ χ : 𝔸ᶠ[F]ˣ →* ℂˣ, IsLocallyConstant χ → (Set.range χ).Finite →
    (∀ u : Fˣ, χ ((data F).δ u) = 1) →
    (∀ u x, σ (J.points.scalar u) x = (χ u).val • x) →
    (∃ d ∈ principalUnits D, r.localNorm Z.norms d = 1 ∧
      ∃ f ∈ W, ∃ y, f (y * r.factor.incl d) ≠ f y) →
      TracePrecision.PrimeTests Z.norms r.v σ e

set_option maxHeartbeats 2200000 in
theorem MovingPrimeTests.complex (hd : B.definite) (law : B.NormTheorem)
    (tests : MovingPrimeTests J r e) : ComplexGalois J.points r e := by
  intro W c χ sm fc rat sc moved
  let σ := Shear.restrict (regular L.H ℂ) W c.stable
  let M : Occurrence J.points.diagonal.range σ :=
    ⟨W,c.stable,c.left,c.smooth,LinearMap.id,Function.surjective_id,fun _ _ => rfl⟩
  have sn := M.smooth_target
  have ad := M.admissible (fun U => J.points.finite_at_level J.compact_normOne hd law U r.v)
  have central (u) (z : W) : σ (J.points.scalar u) z = (χ u).val • z :=
    Subtype.ext (funext (sc _ z.property u))
  obtain ⟨ρ,sat,wild⟩ := TracePrecision.PrimeTests.attachment J c hd law ad
    (tests W c ad χ sm fc rat central moved)
  exact ⟨ρ,sat.1,fun v ne odd => SphericalFrobenius.hecke J odd
    (NormalizedSatake.frobenius J c sn ad odd (sat.2 v ne odd)),fun t => (wild t).elim⟩

variable [StarRing D] [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D)

set_option maxHeartbeats 3300000 in
theorem WildConstituent.prime_tests [ProperSpace D] [IsUltrametricDist D]
    (norm : ∀ x, ‖x‖ = C.absolute x) (odd : (2 : 𝓞 F) ∉ r.v.asIdeal)
    {φ : WildParameter r.v D} (attach : WildConstituent (r := r) J φ e)
    (depth : PositiveDepthComparison (r := r) φ C) : MovingPrimeTests J r e := by
  intro W c σ ad χ sm fc rat central moved
  obtain ⟨d,hd',_,f,mem,y,move⟩ := moved
  have nf : f ≠ 0 := by
    rintro rfl
    exact move rfl
  have sn := smooth_constituent c
  have ir := restrict_simple c.stable c.simple
  let x : W := ⟨f,mem⟩
  have nx : x ≠ 0 := fun e => nf (congrArg Subtype.val e)
  obtain ⟨E,nt,τ,snτ,adτ,irτ,_,fac⟩ := r.exists_factor σ sn ad ir nx
  have : FiniteDimensional ℂ E := division_finite snτ adτ irτ

  obtain ⟨ρ,ct,split,tr⟩ := attach W c ad χ sm fc rat central (E := ↥E) τ snτ irτ fac
  have := nontrivial_constituent c
  refine TracePrecision.of_attachment J (p := r.v) (ρ := ρ) sn ad ir odd ⟨ct,split⟩ ?_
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

