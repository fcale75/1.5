import ACSP.NormOneAverage
import ACSP.MovedUnitAction
import ACSP.AverageGalois

/-! # The odd division prime using only traces at good primes

Only constituents moved by a principal unit of reduced norm one
need a Galois representation. When a determinant twist kills wild inertia, ask for the tame equation
for some local norm twist. The local character disappears on units of
norm one. This avoids comparing global central eigenvalues.
-/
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
variable (P : Points B N)
local notation "G" => P.diagonal.range
local notation "Y" => Classes (G) V.toSubgroup → K₂


open OddDivision Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero

def NormOneGalois (r : L.Place Dˣ) [StarRing D] [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D) : Prop :=
  ∀ (V : OpenSubgroup L.H) (cv : IsCompact (V : Set L.H))
    (div : DivisionLevel r.factor V.toSubgroup) [Fintype (Classes (G) V.toSubgroup)]
    (a : N.primes V r.v r.v → K₂) (W : Submodule K₂ (Classes (G) V.toSubgroup → K₂)),
    let π := localAction (G) K₂ div.normalizes
    W ≤ cuspSpace (r := r) N (G) cv a → W ≠ ⊥ → Stable π W →
    (∀ Z ≤ W, Stable π Z → Z ≠ ⊥ → Z = W) → (∀ f ∈ W, CentralEigen P f) →
    (¬ ∀ y ∈ W, ∀ d ∈ principalUnits D, r.localNorm N d = 1 → π d y = y) →
    ∃ f ∈ W, f ≠ 0 ∧ ∃ ρ : Galois F →* GL (Fin 2) K₂,
      (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
      (∀ q, a q = (ρ ((R).frob q.val)).val.trace) ∧
      (∀ q : N.primes V r.v r.v, (R).inertia q.val ≤ ρ.ker) ∧
      (∀ j : ℕ, Nat.card (ρ.comp ((R).wild r.v).subtype).range = 2*j+1 →
        (R).wild r.v ≤ (FiniteIdeles.CentralTwist.twist ρ j).ker →
        ∃ (n : ℕ) (d : Fin n → Dˣ) (l : (Classes (G) V.toSubgroup → K₂) →ₗ[K₂] K₂),
          NormOneAverage π (r.localNorm N) d ∧ l f ≠ 0 ∧ AverageEquation C d (fun g => l (π g f)))

def LocalTwistGalois (r : L.Place Dˣ) [StarRing D] [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D) : Prop :=
  ∀ (V : OpenSubgroup L.H) (cv : IsCompact (V : Set L.H))
    (div : DivisionLevel r.factor V.toSubgroup) [Fintype (Classes (G) V.toSubgroup)]
    (a : N.primes V r.v r.v → K₂) (W : Submodule K₂ (Classes (G) V.toSubgroup → K₂)),
    let π := localAction (G) K₂ div.normalizes
    W ≤ cuspSpace (r := r) N (G) cv a → W ≠ ⊥ → Stable π W →
    (∀ Z ≤ W, Stable π Z → Z ≠ ⊥ → Z = W) → (∀ f ∈ W, CentralEigen P f) →
    (¬ ∀ y ∈ W, ∀ d ∈ principalUnits D, r.localNorm N d = 1 → π d y = y) →
    ∃ f ∈ W, f ≠ 0 ∧ ∃ ρ : Galois F →* GL (Fin 2) K₂,
      (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
      (∀ q, a q = (ρ ((R).frob q.val)).val.trace) ∧
      (∀ q : N.primes V r.v r.v, (R).inertia q.val ≤ ρ.ker) ∧
      (∀ j : ℕ, Nat.card (ρ.comp ((R).wild r.v).subtype).range = 2*j+1 →
        (R).wild r.v ≤ (FiniteIdeles.CentralTwist.twist ρ j).ker →
        ∃ (χ : (r.v.adicCompletion F)ˣ →* K₂ˣ)
          (l : (Classes (G) V.toSubgroup → K₂) →ₗ[K₂] K₂) (m : ℕ),
          l f ≠ 0 ∧ m ≤ 2 ∧ ZetaEquation C m 0 (fun g => (χ (r.localNorm N g)).val * l (π g f)))

def TraceProjectiveGalois (r : L.Place Dˣ) : Prop :=
  ∀ (V : OpenSubgroup L.H) (cv : IsCompact (V : Set L.H))
    (div : DivisionLevel r.factor V.toSubgroup) [Fintype (Classes (G) V.toSubgroup)]
    (a : N.primes V r.v r.v → K₂) (f : Classes (G) V.toSubgroup → K₂),
    f ∈ cuspSpace (r := r) N (G) cv a → f ≠ 0 → CentralEigen P f →
    (¬ ∀ d ∈ principalUnits D, r.localNorm N d = 1 → localAction (G) K₂ div.normalizes d f = f) →
    ∃ ρ : Galois F →* GL (Fin 2) K₂, (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
      (∀ q, a q = (ρ ((R).frob q.val)).val.trace) ∧
      (∀ q : N.primes V r.v r.v, (R).inertia q.val ≤ ρ.ker) ∧
      ¬ WildReciprocity.Scalar (R) r.v ρ

theorem TraceProjectiveGalois.projective (h : TraceProjectiveGalois P r)
    (hd : B.definite) (norm : B.NormTheorem) (compact : CompactSpace (N.ν.ker ⧸ P.normOne.range))
    {t : ℕ} [Fact t.Prime] (s : Split N ℚ_[t]) (M : Standard L s.v (N.n s.v))
    (odd : AwayFromTwo s.v) (ne : r.v ≠ s.v) :
    s.MovingForms (R) (G) r := by
  rintro U cu full div fin e W sub _ _ _ ⟨f,hf,d,unit,one,moved⟩
  have nz : f ≠ 0 := by
    rintro rfl
    exact moved (map_zero _)
  obtain ⟨V,a,cv,hv,tr,away⟩ := s.move_to_full M cu full
  have dv := move_division (away r.v ne) div tr
  have := P.finite_at_level compact hd norm V r.v
  let _ := Fintype.ofFinite (Classes (G) V.toSubgroup)
  obtain ⟨u,g,hg,cg,ng,agree,detect⟩ := moved_unit_action P tr away cu cv (sub hf) nz ne div dv
  obtain ⟨ρ,ct,trace,ur,wild⟩ := h V cv dv u g hg ng cg
    (fun fix => moved (detect fix d unit one))
  have good : N.Good V r.v r.v s.v := ⟨⟨M⟩,odd,ne.symm,ne.symm,hv⟩
  exact ⟨ρ,ct,ur ⟨s.v,good⟩,fun q => (agree q).trans (trace _),wild⟩

variable [StarRing D] [IsUltrametricDist D] [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D)

theorem LocalTwistGalois.norm_one (norm : ∀ x, ‖x‖ = C.absolute x) (h : LocalTwistGalois P r C) :
    NormOneGalois P r C := by
  intro V cv div fin a W π sub ne st irr cent moved
  obtain ⟨f,hf,nf,ρ,ct,tr,ur,test⟩ := h V cv div a W sub ne st irr cent moved
  refine ⟨f,hf,nf,ρ,ct,tr,ur,fun j order tame => ?_⟩
  obtain ⟨χ,l,m,nz,dim,fe⟩ := test j order tame
  have : Finite π.range := finite_action _
  obtain ⟨n,d,avg⟩ := exists_norm_one_average π (r.localNorm N)
  exact ⟨n,d,l,avg,nz,fe.norm_one C norm dim avg.2.1⟩

set_option maxHeartbeats 1200000 in
theorem NormOneGalois.trace (norm : ∀ x, ‖x‖ = C.absolute x) (h : NormOneGalois P r C)
    {p : ℕ} (prime : p.Prime) (odd : Odd p) (over : (p : 𝓞 F) ∈ r.v.asIdeal) :
    TraceProjectiveGalois P r := by
  intro V cv div fin a f cusp nf cent moved
  let π := localAction (G) K₂ div.normalizes
  have : Finite π.range := finite_action _
  obtain ⟨W,sub,ne,st,irr,detect⟩ := simple_detects π nf {d | d ∈ principalUnits D ∧ r.localNorm N d = 1}
  have hf : cyclic π f ≤ cuspSpace (r := r) N (G) cv a := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact cusp_stable cv a (squareFactors_range B P.diagonal) div g _ cusp
  obtain ⟨y,hy,ny,ρ,ct,tr,ur,test⟩ := h V cv div a W (sub.trans hf) ne st irr
    (fun _ hw => central_cyclic P div (sub hw) cent)
    (fun fix => moved fun g hg one => detect (fun z hz d hd => fix z hz d hd.1 hd.2) g ⟨hg,one⟩)
  refine ⟨ρ,ct,tr,ur,fun sc => ?_⟩
  obtain ⟨j,order,tame⟩ := FiniteIdeles.CentralTwist.tame_twist ρ prime odd over ct sc
  obtain ⟨n,d,l,avg,nz,fe⟩ := test j order tame
  have sum := fe.sum C norm (fun i => (avg.2.1 i).1)
  rw [map_one] at sum
  have fix := avg.fixed st irr hy l nz sum
  exact moved fun g hg one => detect (fun z hz d hd => fix z hz d hd.1 hd.2) g ⟨hg,one⟩

end
end ACSP.LocalGroups
