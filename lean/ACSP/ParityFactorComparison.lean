import ACSP.AuxiliaryTraceComparison
import ACSP.PlaceQuotientFactor
import ACSP.WildTransport

/-! # Two inducing characters on the genuine tensor factor

Use the inverse cyclotomic character for arithmetic reciprocity
on wild inertia at the degree-one auxiliary primes.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

open TwoLines FiniteIdeles

namespace AtOdd
variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (good : ∀ q : S, regularAt B q.val)
    (C : FiniteIdeles.Reciprocity F) {R : ReductionAtTwo B r}


variable (U : AtReduction J R) {W Z : Submodule (Coeff 2) (P.norms.ν.ker → Coeff 2)}
    {A E G : Set (HeightOneSpectrum (𝓞 F))} {ε : TwoLines.Quadratic (Galois F)}

variable (Y : L.Box)

variable (reg : ∀ q : A, regularAt B q.val) (m : A → ℕ)
    (lev : ∀ q : A, Y.U q.val = localLevel J d (reg q).2.some (m q))


open Hecke
local notation "K₂" => PadicAlgCl 2
local notation "Γ₀" => J.points.diagonal.range
local notation "V₀" => withScalars J.points.scalar Y.level.toSubgroup
variable (σ : order (PadicAlgCl 2) →+* Coeff 2)
    (f : forms J Y) (a : away S E → PadicAlgCl 2)


variable (ρ : Galois F →* GL (Fin 2) (order (PadicAlgCl 2)))


open GLTwo
local notation "Rec" => QuadraticForms.quadraticReciprocity F

def WildCharacters (v : Pl) (χ : (Fin 2 → (v.adicCompletion F)ˣ) →* K₂ˣ)
    (α β : Galois (v.adicCompletion F) →* K₂ˣ) : Prop :=
  ∀ [Fact (below v).Prime] (e : v.adicCompletion F ≃+* ℚ_[below v]), Continuous e →
    Continuous e.symm → ∀ g ∈ LocalInertia.wild ℚ_[below v],
      α (LocalInertia.transport e g) = χ (GLTwo.coordinate 0 (LocalInertia.wildUnit e g)) ∧
      β (LocalInertia.transport e g) = χ (GLTwo.coordinate 1 (LocalInertia.wildUnit e g))

theorem WildCharacters.step (h : degreeOne v) {χ : (Fin 2 → (v.adicCompletion F)ˣ) →* K₂ˣ}
    {α β : Galois (v.adicCompletion F) →* K₂ˣ} (matchχ : WildCharacters v χ α β) :
    ∃ w ∈ localWild (Rec) v, ∃ s : (v.adicCompletion F)ˣ, s.val = 1 + (below v : v.adicCompletion F) ∧
      GLTwo.quotient χ s = α w / β w := by
  obtain ⟨hp,e,ct,cs⟩ := h.2.2.1
  obtain ⟨g,hg,eq⟩ := LocalInertia.wildUnit_step e
  obtain ⟨one,two⟩ := matchχ e ct cs g hg
  refine ⟨LocalInertia.transport e g,?_,_,eq,?_⟩
  · exact ⟨_,LocalInertia.transport_wild e ct hg,rfl⟩
  rw [one,two]
  rfl

def FactorComparison : Prop :=
  ∀ Q : SimpleQuotient (regular L.H K₂) (pullClass Γ₀ V₀ K₂ f), ∀ l : A,
    ∀ {X : Type} [AddCommGroup X] [Module K₂ X] [Nontrivial X]
      (τ : GL (Fin 2) (l.val.adicCompletion F) →* X ≃ₗ[K₂] X),
      Smooth τ → Admissible τ → (∀ Z, Weil.Stable τ Z → Z ≠ ⊥ → Z = ⊤) →
      IsTensorFactor (secondGL (reg l).2.some d J).factor Q.σ τ →
      ∀ y, y ≠ 0 → ∀ H : Series (l.val.adicCompletionIntegers F).toSubring τ y,
      ∃ α β : Galois (l.val.adicCompletion F) →* K₂ˣ,
        (∀ g, (ρ ((Rec).decomposition l.val g)).val.trace.val = (α g).val + (β g).val) ∧
        WildCharacters l.val H.χ α β

set_option maxHeartbeats 2500000 in
theorem FactorComparison.principal (hd : B.definite) (norm : B.NormTheorem)
    (one : ∀ q : A, degreeOne q.val) (cmp : FactorComparison J d Y reg f ρ) :
    PrincipalComparison J d (Rec) Y reg f ρ := by
  intro Q l
  let p₀ := (secondGL (reg l).2.some d J).toPlace
  change ∀ Z : SimpleQuotient (Q.σ.comp p₀.factor.incl) (imageVector Q), _
  intro Z y ny H
  let p := (secondGL (reg l).2.some d J).toPlace
  have op : IsOpen (V₀ : Set L.H) := Subgroup.isOpen_mono le_sup_right Y.level.isOpen
  let M := occurrence Q op
  have ad := M.admissible (fun U => J.points.finite_at_level J.compact_normOne hd norm U l.val)
  obtain ⟨sm,adm,tensor⟩ := p.local_quotient Q.σ M.smooth_target ad Q.irreducible
    (x := imageVector Q) Q.nz Z
  have nt : Nontrivial (cyclic (Q.σ.comp p₀.factor.incl) (imageVector Q) ⧸ Z.N) :=
    ⟨y,0,ny⟩
  obtain ⟨α,β,tr,matchχ⟩ := cmp Q l Z.σ sm adm Z.irreducible tensor y ny H
  obtain ⟨w,hw,s,hs,r⟩ := WildCharacters.step (one l) matchχ
  refine ⟨α,β,tr,w,hw,s,?_,r⟩
  rw [← Nat.card_eq_fintype_card]
  change s.val = 1 + (Nat.card (IsLocalRing.ResidueField (l.val.adicCompletionIntegers F)) :
    l.val.adicCompletion F)
  rw [LocalHamilton.residue_card,norm_prime,(one l).2.1,pow_one]
  exact hs

end AtOdd
end FiniteIsometries
end
end ACSP.Arithmetic

