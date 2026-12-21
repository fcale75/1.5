import ACSP.LevelTraceAttachment

/-! # Testing the trace identity with Hecke eigenvalues alone

Use one finite Galois quotient for each precision. The trace attached
to a conjugacy class can be read from any good prime representing it.
Products in the identity use representatives in the quotient itself. -/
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

variable {Q G S : Type} [Group G] [CommRing S]

def Reads (v : Q → G) (a : Q → S) (g : G) (z : S) : Prop :=
  ∃ q : Q, IsConj g (v q) ∧ a q = z

structure HeckeTable (v : Q → G) (a : Q → S) : Prop where
  equal : ∀ q r, IsConj (v q) (v r) → a q = a r
  identity : ∀ q, v q = 1 → a q = 2
  triple : ∀ x y z : G, ∀ r s t u v' w l m : S,
    Reads v a x r → Reads v a y s → Reads v a z t →
    Reads v a (x*y) u → Reads v a (x*z) v' → Reads v a (y*z) w →
    Reads v a (x*y*z) l → Reads v a (x*z*y) m →
    l + m = u*t + v'*s + w*r - r*s*t

variable {v : Q → G} {b : Q → S}

theorem HeckeTable.of_trace (t : G → S) (ps : TwoLines.PseudoTrace t)
    (eq : ∀ q, t (v q) = b q) : HeckeTable v b := by
  have value {x : G} {r : S} (h : Reads v b x r) : t x = r := by
    obtain ⟨q,hq,rfl⟩ := h
    exact (class_of_cyclic ps.cyclic hq).trans (eq q)
  refine ⟨fun q r h => (eq q).symm.trans ((class_of_cyclic ps.cyclic h).trans (eq r)),
    fun q h => by rw [← eq,h,ps.two],?_⟩
  intro x y z r s t' u v' w l m a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈
  simpa only [value a₁,value a₂,value a₃,value a₄,value a₅,value a₆,value a₇,value a₈]
    using ps.triple x y z

theorem HeckeTable.trace (tbl : HeckeTable v b) (hit : ∀ x, ∃ q, IsConj x (v q)) :
    ∃ t : G → S, TwoLines.PseudoTrace t ∧ ∀ q, t (v q) = b q := by
  choose q h using hit
  let t := fun x => b (q x)
  have read (x) : Reads v b x (t x) := ⟨q x,h x,rfl⟩
  refine ⟨t,⟨?_,?_,?_⟩,fun r => tbl.equal _ _ (h (v r)).symm⟩
  · apply tbl.identity
    obtain ⟨g,hg⟩ := isConj_iff.mp (h 1)
    rw [← hg,mul_one,mul_inv_cancel]
  · intro x y
    have conj : IsConj (x*y) (y*x) := isConj_iff.mpr ⟨y,by rw [← mul_assoc,mul_assoc,
      mul_inv_cancel,mul_one]⟩
    exact tbl.equal _ _ ((h _).symm.trans (conj.trans (h _)))
  intro x y z
  exact tbl.triple x y z _ _ _ _ _ _ _ _ (read _) (read _) (read _) (read _)
    (read _) (read _) (read _) (read _)

def FiniteTables (a : N.primes V p p → PadicAlgCl 2) : Prop :=
  ∃ b : N.primes V p p → O, (∀ q, (b q).val = a q) ∧ ∀ n : ℕ,
    ∃ (U : Subgroup (Galois F)) (_ : U.Normal), IsOpen (U : Set (Galois F)) ∧
      (∀ q : N.primes V p p, (R).inertia q.val ≤ U) ∧
      HeckeTable (fun q : N.primes V p p => QuotientGroup.mk' U ((R).frob q.val))
        (fun q => reduce n (b q))

theorem FiniteTables.traces (h : FiniteTables a) (ord : N.StandardAlmostEverywhere)
    (cp : IsCompact (V : Set L.H)) : LevelTraces a := by
  obtain ⟨b,eq,all⟩ := h
  let frob := fun q : N.primes V p p => (R).frob q.val
  have dense : Dense {x | ∃ q, IsConj x (frob q)} := by
    apply Dense.mono _ ((R).toFrobeniusPlaces.dense (Norms.good_cofinite ord cp p p))
    rintro x ⟨q,hq,c⟩
    exact ⟨⟨q,hq⟩,c⟩
  intro n
  obtain ⟨U,norm,op,ur,tbl⟩ := all n
  obtain ⟨t,ps,tr⟩ := tbl.trace (frobenius_classes frob dense U op)
  let π := QuotientGroup.mk' U
  let _ := QuotientGroup.discreteTopology op
  have ct : Continuous π := QuotientGroup.continuous_mk
  refine ⟨t ∘ π,(IsLocallyConstant.of_discrete t).comp_continuous ct,⟨?_,?_,?_⟩,?_⟩
  · rw [Function.comp_apply,map_one,ps.two]
  · intro x y
    simp only [Function.comp_apply,map_mul]
    exact ps.cyclic _ _
  · intro x y z
    simp only [Function.comp_apply,map_mul]
    exact ps.triple _ _ _
  intro q
  refine ⟨⟨b q,eq q,tr q⟩,?_⟩
  intro i hi g
  have one : π i = 1 := (QuotientGroup.eq_one_iff _).mpr (ur q hi)
  rw [Function.comp_apply,map_mul,one,one_mul]
  rfl

end TracePrecision
end
end ACSP.LocalGroups
