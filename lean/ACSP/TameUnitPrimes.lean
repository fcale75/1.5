import ACSP.ProjectiveTraceKernel

/-! # Nonscalar wild action by testing unit traces at good primes

Trivial Frobenius in the projective residual quotient means that
the matrix is scalar after reduction. Its trace then vanishes. -/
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


open Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.AtOdd
namespace TracePrecision
local notation "O" => order (PadicAlgCl 2)
local notation "k₂" => AlgebraicClosure (ZMod 2)
variable {ρ : Galois F →* GL (Fin 2) (PadicAlgCl 2)}
    {a : N.primes V p p → PadicAlgCl 2}

def UnitPrimes (a : N.primes V p p → PadicAlgCl 2) : Prop :=
  ∀ U : Subgroup (Galois F), U.Normal → IsOpen (U : Set (Galois F)) →
    (R).wild p ≤ U → ∃ q : N.primes V p p, degreeOne q.val ∧ (R).frob q.val ∈ U ∧
      ∃ x : O, x.val = a q ∧ (padic_reduction 2).choose x ≠ 0

theorem UnitPrimes.nonscalar (h : UnitPrimes a)
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (tr : ∀ q, a q = (ρ ((R).frob q.val)).val.trace) :
    ¬ WildReciprocity.Scalar (R) p ρ := by
  intro sc
  let M := Hecke.integralModel ρ ct
  let π := (padic_reduction 2).choose
  have le : (R).wild p ≤ M.projectiveKernel π := by
    intro g hg
    obtain ⟨c,hc⟩ := sc ⟨g,hg⟩
    exact M.projective_of_scalar π hc
  obtain ⟨q,_,mem,x,hx,nz⟩ := h _ (M.projective_normal π) (M.projective_open π) le
  have eq : x = (M.τ ((R).frob q.val)).val.trace := Subtype.ext
    (hx.trans ((tr q).trans (M.trace _).symm))
  rw [eq] at nz
  exact nz (M.projective_trace π mem)

theorem unit_primes (ord : N.StandardAlmostEverywhere) (cp : IsCompact (V : Set L.H))
    (odd : (2 : 𝓞 F) ∉ p.asIdeal)
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (tr : ∀ q, a q = (ρ ((R).frob q.val)).val.trace)
    (ns : ¬ WildReciprocity.Scalar (R) p ρ) : UnitPrimes a := by
  let M := Hecke.integralModel ρ ct
  let π := (padic_reduction 2).choose
  intro U norm op le
  by_contra no
  apply ns
  intro g
  obtain ⟨m,hm,pow⟩ := residual_wild_order (below_prime p) (odd_below odd) (below_mem p) ct g
  have per : M.τ g.val ^ m = 1 := by
    rw [← _root_.map_pow,← MonoidHom.mem_ker,M.kernel,MonoidHom.mem_ker,_root_.map_pow,pow]
  have t (y : Galois F) : π (M.τ y).val.trace = (M.modRep π y).val.trace := by
    rw [AddMonoidHom.map_trace]
    rfl
  have z : π (M.τ g.val).val.trace = 0 := by
    have exc := (mem_cofinite.mp (Norms.good_cofinite ord cp p p)).image below
    have inside : ∀ᶠ x in 𝓝 g.val, x ∈ U := op.mem_nhds (le g.property)
    have near := inside.and ((M.modRep_lc π).eventually_eq g.val)
    obtain ⟨x,⟨q,deg,out,conj⟩,mem,val⟩ := (degree_one_dense F _ exc).inter_nhds_nonempty near
    have good := of_not_not (fun bad => out ⟨q,bad,rfl⟩)
    have fq : (R).frob q ∈ U := by
      have eq : IsConj x ((R).frob q) := conj
      obtain ⟨u,hu⟩ := isConj_iff.mp eq
      rw [← hu]
      exact norm.conj_mem _ mem _
    rw [t,← val,TwoLines.trace_eq ((M.modRep π).map_isConj conj.symm),← t]
    by_contra ne
    exact no ⟨⟨q,good⟩,deg,fq,_,(M.trace _).trans (tr ⟨q,good⟩).symm,ne⟩
  obtain ⟨c,hc⟩ := Inertia.scalar_of_odd_order π _ z ⟨m,hm,per⟩
  exact ⟨c.val,M.scalar_back _ hc⟩

end TracePrecision
end
end ACSP.LocalGroups
