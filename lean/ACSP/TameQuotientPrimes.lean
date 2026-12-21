import ACSP.WildTraceFour
import ACSP.PseudoSatakeAttachment

/-! # Detecting wild ramification by Hecke traces at degree-one primes

For every finite Galois quotient tame at p, look at primes with trivial
Frobenius in the quotient. Nontrivial wild action is equivalent to finding
a trace different from two modulo four outside any finite exceptional set.
The converse takes the quotient defined by the representation modulo four. -/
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

def TameQuotientTest (N : Norms (F := F) L) (p : Pl)
    (σ : L.H →* X ≃ₗ[ℂ] X) (e : K₂ ≃+* ℂ) : Prop :=
  ∀ U : Subgroup (Galois F), U.Normal → IsOpen (U : Set (Galois F)) →
    (R).wild p ≤ U → ∀ E : Set Pl, E.Finite →
      ∃ q : Pl, q ∉ E ∧ degreeOne q ∧ (R).frob q ∈ U ∧
        ∃ P, NormalizedSatake N σ q P ∧ ∃ a : O, e a.val = -P.coeff 1 ∧ reduce 2 a ≠ 2

omit [NumberField F] in
theorem reduction_kernel (M : Hecke.IntegralModel ρ) :
    ∃ U : Subgroup (Galois F), U.Normal ∧ IsOpen (U : Set (Galois F)) ∧
      ρ.ker ≤ U ∧ ∀ g ∈ U, value 2 M g = 2 := by
  let f := Hecke.reduction (fun _ : Unit => M.τ) (GaloisFamily.modulus (K₂) 2)
  refine ⟨f.ker,inferInstance,?_,?_,?_⟩
  · apply Hecke.reduction_open _ _ (fun _ => M.cont)
    have eq : (GaloisFamily.modulus (K₂) 2 : Set (O)) = {x | (2:O)^2 ∣ x} :=
      Set.ext fun _ => Ideal.mem_span_singleton
    rw [eq]
    exact open_multiples (pow_ne_zero 2 two_ne_zero)
  · rw [← M.kernel]
    intro g hg
    apply MonoidHom.mem_ker.mpr
    funext i
    change GeneralLinearGroup.map (reduce 2) (M.τ g) = 1
    rw [MonoidHom.mem_ker.mp hg,map_one]
  intro g hg
  have eq : GeneralLinearGroup.map (reduce 2) (M.τ g) = 1 :=
    congrFun (MonoidHom.mem_ker.mp hg) ()
  have t := congrArg (fun z : GL (Fin 2) (Residue 2) => z.val.trace) eq
  simpa only [value,trace_fin_two,GeneralLinearGroup.map_apply,map_add,Units.val_one,
    Matrix.one_apply_eq,one_add_one_eq_two] using t

theorem TameQuotientTest.wild (h : TameQuotientTest N p σ e)
    (sat : SatakeTraces N σ e ρ) : ¬ (R).wild p ≤ ρ.ker := by
  intro tame
  let M := integralModel ρ sat.1
  obtain ⟨U,norm,op,le,kill⟩ := reduction_kernel M
  obtain ⟨q,out,deg,mem,P,hP,a,ha,bad⟩ := h U norm op (tame.trans le) _ (mem_cofinite.mp sat.2)
  have eq : a = (M.τ ((R).frob q)).val.trace := by
    apply Subtype.ext
    apply e.injective
    rw [M.trace,ha]
    exact (of_not_not out deg P hP).symm
  exact bad (eq.symm ▸ kill _ mem)

include J in
theorem test_of_wild [Nontrivial X] (sm : Smooth σ) (ad : Admissible σ)
    (ir : ∀ U, Stable σ U → U ≠ ⊥ → U = ⊤)
    (odd : (2 : 𝓞 F) ∉ p.asIdeal)
    (sat : SatakeTraces Z.norms σ e ρ) (h : ¬ (R).wild p ≤ ρ.ker) :
    TameQuotientTest Z.norms p σ e := by
  obtain ⟨g,hg,moved⟩ := Set.not_subset.mp h
  let M := integralModel ρ sat.1
  have bad : value 2 M g ≠ 2 := fun t => moved (MonoidHom.mem_ker.mpr
    ((wild_four sat.1 M odd hg).mp t))
  intro U norm op le E fin
  have avoid : ∀ᶠ v in cofinite, v ∉ E := fin.compl_mem_cofinite
  have exc := (mem_cofinite.mp ((avoid.and
    (NormalizedSatake.cofinite_unique J sm ad ir p)).and (interpolates 2 M sat).2.2)).image below
  have inside : ∀ᶠ x in 𝓝 g, x ∈ U := op.mem_nhds (le hg)
  have near := inside.and ((smooth 2 M).eventually_eq g)
  obtain ⟨x,⟨q,deg,out,conj⟩,mem,val⟩ := (degree_one_dense F _ exc).inter_nhds_nonempty near
  obtain ⟨⟨ok,_,_,P,hP,_⟩,trace⟩ := of_not_not fun no => out ⟨q,no,rfl⟩
  have fq : (R).frob q ∈ U := by
    have eq : IsConj x ((R).frob q) := conj
    obtain ⟨u,hu⟩ := isConj_iff.mp eq
    rw [← hu]
    exact norm.conj_mem _ mem _
  obtain ⟨a,ha,ea⟩ := trace deg P hP
  refine ⟨q,ok,deg,fq,P,hP,a,ha,?_⟩
  exact fun eq => bad (val.symm.trans ((class_value 2 M conj).trans (ea.trans eq)))

end TracePrecision
end
end ACSP.LocalGroups
