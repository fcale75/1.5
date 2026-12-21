import ACSP.PseudoSatakeAttachment
import ACSP.TwistAverageGalois

/-! # Lifting finite trace data at one fixed level

All good eigenvalues lie in the span of the ratios of the values of
a single function on the finite class set. This gives compactness even
though the coefficient field is the algebraic closure of Q₂. -/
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

theorem level_span (cp : IsCompact (V : Set L.H))
    [Finite (Classes Γ V.toSubgroup)] {f : Classes Γ V.toSubgroup → K₂} (nf : f ≠ 0)
    (eig : ∀ q, hecke K₂ Γ V.toSubgroup (Norms.operator cp q).S f = a q • f) :
    ∃ E : Submodule ℚ_[2] K₂, FiniteDimensional ℚ_[2] E ∧ ∀ q, a q ∈ E := by
  obtain ⟨z,hz⟩ := Function.ne_iff.mp nf
  change f z ≠ 0 at hz
  let v := fun x => f x / f z
  let E := Submodule.span ℚ_[2] (Set.range v)
  refine ⟨E,FiniteDimensional.span_of_finite _ (Set.finite_range v),?_⟩
  intro q
  have e := congrFun (eig q) z
  change ∑ g ∈ (Norms.operator cp q).S, f (DoubleCoset.mk Γ V.toSubgroup (z.out*g)) =
    a q * f z at e
  rw [← (div_eq_iff hz).mpr e,Finset.sum_div]
  exact Submodule.sum_mem E (fun g _ => Submodule.subset_span
    ⟨DoubleCoset.mk Γ V.toSubgroup (z.out*g),rfl⟩)

def LevelTraces (a : N.primes V p p → PadicAlgCl 2) : Prop :=
  ∀ n, ∃ T : Galois F → Residue n, IsLocallyConstant T ∧ TwoLines.PseudoTrace T ∧
    ∀ q, (∃ x : O, x.val = a q ∧ T ((R).frob q.val) = reduce n x) ∧
      ∀ i ∈ (R).inertia q.val, ∀ g, T (i*g) = T g

theorem class_of_cyclic {G S : Type} [Group G] {t : G → S}
    (cyc : ∀ x y, t (x*y) = t (y*x)) {x y : G} (h : IsConj x y) : t x = t y := by
  obtain ⟨u,rfl⟩ := isConj_iff.mp h
  rw [cyc (u*x),← mul_assoc,inv_mul_cancel,one_mul]

theorem simultaneous_level (ord : N.StandardAlmostEverywhere)
    (cp : IsCompact (V : Set L.H)) (t : ∀ n, Galois F → Residue n)
    (lc : ∀ n, IsLocallyConstant (t n)) (ps : ∀ n, TwoLines.PseudoTrace (t n))
    (g : Galois F) (u : Finset ℕ) :
    ∃ q : N.primes V p p, ∀ n ∈ u, t n ((R).frob q.val) = t n g := by
  have near : ∀ᶠ y in 𝓝 g, ∀ n ∈ u, t n y = t n g :=
    (eventually_all_finset _).mpr fun n _ => (lc n).eventually_eq g
  have exc := (mem_cofinite.mp (Norms.good_cofinite ord cp p p)).image below
  obtain ⟨y,⟨v,_,out,conj⟩,same⟩ := (degree_one_dense F _ exc).inter_nhds_nonempty near
  exact ⟨⟨v,of_not_not fun bad => out ⟨v,bad,rfl⟩⟩,fun n hn =>
    (class_of_cyclic (ps n).cyclic conj).symm.trans (same n hn)⟩

theorem LevelTraces.lift (h : LevelTraces a) (ord : N.StandardAlmostEverywhere)
    (cp : IsCompact (V : Set L.H)) (E : Submodule ℚ_[2] K₂) [FiniteDimensional ℚ_[2] E]
    (span : ∀ q, a q ∈ E) :
    ∃ t : Galois F → O, Continuous (fun g => (t g).val) ∧
      TwoLines.PseudoTrace (fun g => (t g).val) ∧
      ∀ q, (t ((R).frob q.val)).val = a q ∧ ∀ i ∈ (R).inertia q.val, ∀ g, t (i*g) = t g := by
  choose T lc ps ht using h
  have each (g : Galois F) : ∃ x : O, x.val ∈ E ∧ ∀ n, reduce n x = T n g := by
    apply solve E (fun n => T n g)
    intro u
    obtain ⟨q,hq⟩ := simultaneous_level (p := p) ord cp T lc ps g u
    obtain ⟨x,hx,_⟩ := (ht 0 q).1
    refine ⟨x,hx.symm ▸ span q,?_⟩
    intro n hn
    obtain ⟨y,hy,eq⟩ := (ht n q).1
    rw [show x = y from Subtype.ext (hx.trans hy.symm),← eq,hq n hn]
  choose t _ eq using each
  have iden (n) : (fun g => reduce n (t g)) = T n := funext fun g => eq g n
  refine ⟨t,continuous_of_reductions t (fun n => by rw [iden]; exact lc n),
    pseudo_of_reductions t (fun n => by rw [iden]; exact ps n),?_⟩
  intro q
  constructor
  · obtain ⟨x,hx,_⟩ := (ht 0 q).1
    rw [← hx]
    apply congrArg Subtype.val
    apply separate
    intro n
    obtain ⟨y,hy,frob⟩ := (ht n q).1
    rw [eq,frob,show y = x from Subtype.ext (hy.trans hx.symm)]
  intro i hi g
  exact separate fun n => by rw [eq,eq,(ht n q).2 i hi]

end TracePrecision
end
end ACSP.LocalGroups
