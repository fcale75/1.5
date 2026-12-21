import ACSP.SimultaneousTraceLifting

/-! # Constructing the global representation from finite trace identities -/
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



namespace TracePrecision
local notation "O" => order (PadicAlgCl 2)
variable {W : Submodule ℂ (L.H → ℂ)} (c : ComplexConstituent J.points.diagonal.range W)
local notation "σ₀" => Shear.restrict (regular L.H ℂ) W c.stable

def PseudoTests (N : Norms (F := F) L) (σ : L.H →* X ≃ₗ[ℂ] X) (e : K₂ ≃+* ℂ) : Prop :=
  ∀ n, ∃ S : Galois F → Residue n, Interpolates N σ e n S ∧ TwoLines.PseudoTrace S

def TestValue (N : Norms (F := F) L) (σ : L.H →* X ≃ₗ[ℂ] X) (e : K₂ ≃+* ℂ)
    (g : Galois F) (b : ℂ) : Prop :=
  ∀ n, ∃ S : Galois F → Residue n, Interpolates N σ e n S ∧
    ∃ a : O, e a.val = b ∧ S g = reduce n a

theorem test_value (h : SatakeTraces Z.norms σ e ρ) (g : Galois F) :
    TestValue Z.norms σ e g (e (ρ g).val.trace) := by
  let M := integralModel ρ h.1
  exact fun n => ⟨value n M,interpolates n M h,_,congrArg e (M.trace g),rfl⟩

theorem pseudo_tests (h : SatakeTraces Z.norms σ e ρ) :
    PseudoTests Z.norms σ e := by
  let M := integralModel ρ h.1
  let f (g : Galois F) := (M.τ g).val.trace
  have p := TwoLines.PseudoTrace.of_matrix ρ
  have int : TwoLines.PseudoTrace f := by
    have eq : ∀ g, (order K₂).subtype (f g) = (ρ g).val.trace := M.trace
    constructor
    · apply (order K₂).subtype_injective
      rw [eq,map_ofNat]
      exact p.two
    · intro x y
      apply (order K₂).subtype_injective
      rw [eq,eq]
      exact p.cyclic x y
    · intro x y z
      apply (order K₂).subtype_injective
      simp only [map_add,map_sub,map_mul,eq]
      simpa only [map_mul] using p.triple x y z
  intro n
  refine ⟨value n M,interpolates n M h,?_⟩
  change TwoLines.PseudoTrace (fun g => reduce n (f g))
  constructor
  · rw [int.two,map_ofNat]
  · intro x y
    rw [int.cyclic]
  · intro x y z
    simpa only [map_add,map_mul,map_sub] using congrArg (reduce n) (int.triple x y z)

set_option maxHeartbeats 2300000 in
theorem attach_pseudo (p : Pl) (hd : B.definite) (law : B.NormTheorem)
    (ad : Admissible (σ₀)) (good : Tests Z.norms p (σ₀) e)
    (pseudo : PseudoTests Z.norms (σ₀) e) :
    ∃ ρ : Galois F →* GL (Fin 2) K₂, SatakeTraces Z.norms (σ₀) e ρ ∧
      ∀ g b, TestValue Z.norms (σ₀) e g b → e (ρ g).val.trace = b := by
  choose S it ps using pseudo
  obtain ⟨t,ht⟩ := lift J c p hd law ad it
  have ct := continuous_of_reductions t (fun n => by
    rw [show (fun g => reduce n (t g)) = S n from funext (ht n)]
    exact (it n).1)
  have h := pseudo_of_reductions t (fun n => by
    rw [show (fun g => reduce n (t g)) = S n from funext (ht n)]
    exact ps n)
  obtain ⟨ρ,cont,tr⟩ := h.realization ct
  have val (g b) (v : TestValue Z.norms (σ₀) e g b) : e (ρ g).val.trace = b := by
    obtain ⟨_,_,a,ha,_⟩ := v 1
    have eq : t g = a := by
      apply separate
      intro n
      obtain ⟨U,u,x,hx,equal⟩ := v n
      have same : x = a := Subtype.ext (e.injective (hx.trans ha.symm))
      rw [ht,unique J c p ad (it n) u,equal,same]
    rw [tr,eq,ha]
  refine ⟨ρ,⟨cont,?_⟩,val⟩
  have := nontrivial_constituent c
  filter_upwards [NormalizedSatake.cofinite_unique J (smooth_constituent c) ad
    (restrict_simple c.stable c.simple) p] with v hv
  intro _ P sat
  obtain ⟨a,b,eq,test⟩ := good v hv.1 hv.2.1 P sat
  apply val
  intro n
  obtain ⟨U,u,_,ev,_⟩ := test n
  refine ⟨U,u,a,?_,ev⟩
  rw [eq]
  simp [Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_X_pow]

end TracePrecision
end
end ACSP.LocalGroups
