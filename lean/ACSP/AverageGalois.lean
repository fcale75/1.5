import ACSP.CyclicCentralEigen
import ACSP.AverageZeta
import ACSP.ZetaGalois

/-! # One local test on one matrix coefficient per irreducible constituent

Good-prime traces and the central character are attached to an eigenform
in the constituent. Only in the tame case do we ask for the test.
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


open OddDivision Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero

def AverageGalois (r : L.Place Dˣ) [StarRing D] [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D) : Prop :=
  ∀ (V : OpenSubgroup L.H) (cv : IsCompact (V : Set L.H))
    (div : DivisionLevel r.factor V.toSubgroup) [Fintype (Classes (G) V.toSubgroup)]
    (a : N.primes V r.v r.v → K₂) (W : Submodule K₂ (Classes (G) V.toSubgroup → K₂)),
    let π := localAction (G) K₂ div.normalizes
    W ≤ cuspSpace (r := r) N (G) cv a → W ≠ ⊥ → Stable π W →
    (∀ Z ≤ W, Stable π Z → Z ≠ ⊥ → Z = W) → (∀ f ∈ W, CentralEigen P f) →
    ∃ f ∈ W, f ≠ 0 ∧ ∃ ρ : Galois F →* GL (Fin 2) K₂,
      (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
      (∀ q, a q = (ρ ((R).frob q.val)).val.trace) ∧ MatchesCenter P r.v r.v cv f ρ ∧
      (∀ q : N.primes V r.v r.v, (R).inertia q.val ≤ ρ.ker) ∧
      ((R).wild r.v ≤ ρ.ker →
        ∃ (n : ℕ) (d : Fin n → Dˣ) (l : (Classes (G) V.toSubgroup → K₂) →ₗ[K₂] K₂),
          PrincipalAverage π d ∧ l f ≠ 0 ∧ AverageEquation C d (fun g => l (π g f)))

variable [StarRing D] [IsUltrametricDist D] [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D)

theorem ZetaGalois.average (norm : ∀ x, ‖x‖ = C.absolute x) (h : ZetaGalois P r C) :
    AverageGalois P r C := by
  intro V cv div fin a W π sub ne _ _ cent
  obtain ⟨f,hf,nf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨ρ,ct,tr,cen,ur,s,cond,m,dim,fe⟩ := h V cv div a f (sub hf) nf (cent f hf)
  refine ⟨f,hf,nf,ρ,ct,tr,cen,ur,fun tame => ?_⟩
  have zero : s = 0 := cond.zero _ fun g hg =>
    MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp (tame ⟨g,hg,rfl⟩))
  subst s
  have : Finite π.range := finite_action _
  obtain ⟨n,d,avg⟩ := exists_principal_average π
  obtain ⟨y,ny⟩ := Function.ne_iff.mp nf
  exact ⟨n,d,LinearMap.proj y,avg,ny,(fe y).average C norm dim avg.2.1⟩

omit [IsUltrametricDist D] in
set_option maxHeartbeats 1200000 in
theorem AverageGalois.good (norm : ∀ x, ‖x‖ = C.absolute x) (h : AverageGalois P r C) :
    GoodPrimeGalois P r := by
  intro V cv div fin a f cusp nf cent
  let π := localAction (G) K₂ div.normalizes
  have : Finite π.range := finite_action _
  obtain ⟨W,sub,ne,st,irr,detect⟩ := simple_detects π nf (principalUnits D)
  have hf : cyclic π f ≤ cuspSpace (r := r) N (G) cv a := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact cusp_stable cv a (squareFactors_range B P.diagonal) div g _ cusp
  obtain ⟨y,hy,ny,ρ,ct,tr,cen,ur,test⟩ := h V cv div a W (sub.trans hf) ne st irr
    (fun _ hw => central_cyclic P div (sub hw) cent)
  refine ⟨ρ,ct,tr,matches_cyclic P div (sub hy) ny cent cv cen,ur,fun tame g hg _ => ?_⟩
  obtain ⟨n,d,l,avg,nz,fe⟩ := test tame
  have sum := fe.sum C norm avg.2.1
  rw [map_one] at sum
  exact detect (avg.fixed st irr hy l nz sum) g hg

end
end ACSP.LocalGroups
