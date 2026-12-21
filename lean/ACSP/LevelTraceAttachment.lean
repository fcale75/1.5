import ACSP.LevelTraceLifting
import ACSP.TameUnitPrimes

/-! # Trace interpolation at one level and the projective wild condition -/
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

def AttachedAtLevel (a : N.primes V p p → PadicAlgCl 2) : Prop :=
  ∃ ρ : Galois F →* GL (Fin 2) K₂, (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
    (∀ q, a q = (ρ ((R).frob q.val)).val.trace) ∧
    (∀ q : N.primes V p p, (R).inertia q.val ≤ ρ.ker) ∧
    ¬ WildReciprocity.Scalar (R) p ρ

theorem LevelTraces.attach (h : LevelTraces a) (units : UnitPrimes a)
    (ord : N.StandardAlmostEverywhere) (cp : IsCompact (V : Set L.H))
    [Finite (Classes Γ V.toSubgroup)] {f : Classes Γ V.toSubgroup → K₂} (nf : f ≠ 0)
    (eig : ∀ q, hecke K₂ Γ V.toSubgroup (Norms.operator cp q).S f = a q • f) :
    AttachedAtLevel a := by
  obtain ⟨E,fd,span⟩ := level_span cp nf eig
  obtain ⟨t,ct,ps,hit⟩ := h.lift ord cp E span
  obtain ⟨σ,cs,tr⟩ := ps.realization ct
  obtain ⟨τ,cont,eq,kill⟩ := TwoLines.maximal_trace_kernel σ cs
  have matchAt (q) : a q = (τ ((R).frob q.val)).val.trace := by
    rw [eq,tr,(hit q).1]
  refine ⟨τ,cont,matchAt,?_,units.nonscalar cont matchAt⟩
  intro q i hi
  apply MonoidHom.mem_ker.mpr
  apply kill
  intro g
  rw [tr,tr,(hit q).2 i hi]

theorem level_of_representation (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (tr : ∀ q, a q = (ρ ((R).frob q.val)).val.trace)
    (ur : ∀ q : N.primes V p p, (R).inertia q.val ≤ ρ.ker) :
    LevelTraces a := by
  let M := integralModel ρ ct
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
  refine ⟨value n M,smooth n M,?_,?_⟩
  · change TwoLines.PseudoTrace (fun g => reduce n (f g))
    constructor
    · rw [int.two,map_ofNat]
    · intro x y
      rw [int.cyclic]
    · intro x y z
      simpa only [map_add,map_mul,map_sub] using congrArg (reduce n) (int.triple x y z)
  intro q
  refine ⟨⟨_,(M.trace _).trans (tr q).symm,rfl⟩,?_⟩
  intro i hi g
  have h : i ∈ M.τ.ker := by rw [M.kernel]; exact ur q hi
  rw [value,value,map_mul,MonoidHom.mem_ker.mp h,one_mul]

theorem AttachedAtLevel.tests (h : AttachedAtLevel a)
    (ord : N.StandardAlmostEverywhere) (cp : IsCompact (V : Set L.H))
    (odd : (2 : 𝓞 F) ∉ p.asIdeal) : LevelTraces a ∧ UnitPrimes a := by
  obtain ⟨ρ,ct,tr,ur,ns⟩ := h
  exact ⟨level_of_representation ct tr ur,unit_primes ord cp odd ct tr ns⟩

end TracePrecision
end
end ACSP.LocalGroups
