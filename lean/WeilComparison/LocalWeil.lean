import Reduction
import ACSP.WeilEveryOpenLevel
import Oscillator
import OAI.RepresentationTheory.Weil.Local.NonarchimedeanCover
import OAI.RepresentationTheory.Weil.Local.NonarchimedeanBareKernel

/-! # The classical Weil representation in Theorem A

The double cover and action are constructed for each nontrivial smooth
integral character. For every covariant residual action, this same
construction admits an integral model reducing to that action.
-/
namespace ACSP.Arithmetic.HamiltonSplit
open Matrix NumberField IsLocalRing Sp Sp.Parameter Sp.Parameter.ClassicalModel
open Hermitian Hermitian.QuaternionModel Kernel OddTower
open OAI.RepresentationTheory.Weil.Local.NonarchimedeanCover.Construction
open OAI.RepresentationTheory.Weil.Local.NonarchimedeanBareKernel.Construction
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
attribute [local instance] TheoremA.residualTwo TheoremA.residualClosed TheoremA.residualAlgebra
set_option maxHeartbeats 3000000

variable {F I : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I] (v : OddPlace F)
local notation "P" => FieldAt v
local notation "O" => Hecke.integers (PadicAlgCl 2)
local notation "k₂" => ResidueField (O)

theorem realized_at_odd_place (I : Type) [Fintype I] [DecidableEq I]
    (χ : Multiplicative P →* (O)ˣ)
    (lc : IsLocallyConstant (fun x : P => χ (.ofAdd x))) (nt : ∃ x, χ (.ofAdd x) ≠ 1) :
    Realized (E := PadicAlgCl 2) («P» := FieldAt v) I (χ := χ) lc := by
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  obtain ⟨ι⟩ := ClassSet.padic_complex 2
  exact from_oscillator ι v.prime.pos v.decay I
    (nonarchimedean_metaplecticProjection_surjective (nondiscrete P))
    (fun _ ψ hu hc hn => nonarchimedean_metaplectic_kernel_sign (nondiscrete P) ψ hu hc hn)
    χ lc nt

theorem reduction_at_odd_place (χ : Multiplicative P →* (O)ˣ)
    (lc : IsLocallyConstant (fun x : P => χ (.ofAdd x))) (nt : ∃ x, χ (.ofAdd x) ≠ 1)
    (ω : GroupSp I P →* Test k₂ I P ≃ₗ[k₂] Test k₂ I P)
    (cov : Covariant (reduce_lc (algebraMap (O) k₂) lc) ω) :
    actualLift (E := PadicAlgCl 2) χ lc ω :=
  actual_of_realized (E := PadicAlgCl 2) χ lc ω (realized_at_odd_place v I χ lc nt)
    (Choices.reduce_classical v χ lc nt ω cov)

variable {D : Type} [DivisionRing D] [StarRing D] [Algebra F D] [CharZero D]
    {B : QuaternionModel F D} {d : I → Fˣ} {R : Type} [Group R]
    (S : Choices B d) (i : I) (ρ : R →* (FiniteIsometries.groups B d).H)
local notation "L" => FiniteIsometries.groups B d
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous

/-- Keep the same congruence subgroup and injection for all odd places
and all characters, now with an actual characteristic-zero lift. -/
theorem AllPlacesAt.actual {W : OpenSubgroup (L).H} (h : AllPlacesAt S i ρ k₂ W) :
    ∃ (le : W ≤ S.level i) (cw : IsCompact (W : Set (L).H)) (dense : DenseRange ρ)
      (_ : Group.FG (lattice ρ W)), ∀ w,
      S.containsBothAt i w ρ (algebraMap (O) k₂) (actualLift (I := I) («P» := FieldAt w) (E := PadicAlgCl 2)) le cw dense := by
  obtain ⟨le,cw,dense,fg,all⟩ := h
  refine ⟨le,cw,dense,fg,fun w => ?_⟩
  exact Choices.containsAt.both S i w ρ le cw dense (algebraMap (O) k₂)
    (actualLift (I := I) («P» := FieldAt w) (E := PadicAlgCl 2)) (reduction_at_odd_place w) (all w)

theorem Choices.containsBothAt.change {k C : Type} [Field k] [CharP k 2]
    [CommRing C] [IsDomain C] {σ : C →+* k}
    {lift lift' : ∀ (χ : Multiplicative P →* Cˣ), IsLocallyConstant (fun x : P => χ (.ofAdd x)) →
      (GroupSp I P →* Test k I P ≃ₗ[k] Test k I P) → Prop}
    {W : OpenSubgroup (L).H} {le : W ≤ S.level i} {cw : IsCompact (W : Set (L).H)}
    [Group.FG (lattice ρ W)] {dense : DenseRange ρ}
    (h : S.containsBothAt i v ρ σ lift le cw dense)
    (change : ∀ χ lc, (∃ x, χ (.ofAdd x) ≠ 1) → ∀ ω, lift χ lc ω → lift' χ lc ω) :
    S.containsBothAt i v ρ σ lift' le cw dense :=
  Exists.imp (fun _ hj => ⟨hj.1,hj.2.1,fun χ lc nt =>
    Exists.imp (fun ω hw => ⟨hw.1,hw.2.1,Exists.imp (fun _ he =>
      ⟨he.1,change χ lc nt ω he.2⟩) hw.2.2⟩) (hj.2.2 χ lc nt)⟩) h

/-- Apply directly to the final clause of TheoremA.classicalIntegralModel.
The very same injection also intertwines the reduction of an actual lift. -/
theorem allClassicalAt.actual {W : OpenSubgroup (L).H} (h : allClassicalAt S i ρ W) :
    ∃ (le : W ≤ S.level i) (cw : IsCompact (W : Set (L).H)) (dense : DenseRange ρ)
      (_ : Group.FG (lattice ρ W)), ∀ w,
      S.containsBothAt i w ρ (algebraMap (O) k₂)
        (actualLift (I := I) («P» := FieldAt w) (E := PadicAlgCl 2)) le cw dense := by
  obtain ⟨le,cw,dense,fg,all⟩ := h
  refine ⟨le,cw,dense,fg,fun w => ?_⟩
  exact Choices.containsBothAt.change w S i ρ (all w) fun χ lc nt ω lifts =>
    actual_of_realized (E := PadicAlgCl 2) χ lc ω (realized_at_odd_place w I χ lc nt) lifts

end
end ACSP.Arithmetic.HamiltonSplit
#print axioms ACSP.Arithmetic.HamiltonSplit.realized_at_odd_place
#print axioms ACSP.Arithmetic.HamiltonSplit.reduction_at_odd_place
#print axioms ACSP.Arithmetic.HamiltonSplit.AllPlacesAt.actual
#print axioms ACSP.Arithmetic.HamiltonSplit.allClassicalAt.actual
