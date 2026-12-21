import ACSP.EvenDivisionUnits
import ACSP.TwistAverageGalois

/-! # Exactly the constituents of dimension greater than two

The dimension is that of the irreducible representation of the local
division group. Multiplicities in the global Hecke eigenspace play no role.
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

def LargeGalois (r : L.Place Dˣ) : Prop :=
  ∀ (V : OpenSubgroup L.H) (cv : IsCompact (V : Set L.H))
    (div : DivisionLevel r.factor V.toSubgroup) [Fintype (Classes (G) V.toSubgroup)]
    (a : N.primes V r.v r.v → K₂) (W : Submodule K₂ (Classes (G) V.toSubgroup → K₂)),
    let π := localAction (G) K₂ div.normalizes
    W ≤ cuspSpace (r := r) N (G) cv a → W ≠ ⊥ → Stable π W →
    (∀ Z ≤ W, Stable π Z → Z ≠ ⊥ → Z = W) → (∀ f ∈ W, CentralEigen P f) →
    2 < Module.finrank K₂ W →
    ∃ ρ : Galois F →* GL (Fin 2) K₂,
      (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
      (∀ q, a q = (ρ ((R).frob q.val)).val.trace) ∧
      (∀ q : N.primes V r.v r.v, (R).inertia q.val ≤ ρ.ker) ∧
      ¬ WildReciprocity.Scalar (R) r.v ρ

variable [StarRing D] [NormedStarGroup D] [ProperSpace D] [IsUltrametricDist D]
    [alg : Algebra (r.v.adicCompletion F) D] (C : QuaternionModel (r.v.adicCompletion F) D)

set_option maxHeartbeats 1700000 in
theorem trace_iff_large (norm : ∀ x, ‖x‖ = C.absolute x)
    (one : ∀ x, r.localNorm N x = 1 → C.normUnits x = 1)
    {p : ℕ} (odd : Odd p) (small : ‖(p:D)‖ < 1) :
    TraceProjectiveGalois P r ↔ LargeGalois P r := by
  constructor
  · intro h V cv div fin a W π sub ne st irr cent large
    obtain ⟨f,hf,nf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
    apply h V cv div a f (sub hf) nf (cent _ hf)
    intro fix
    apply large.not_ge
    apply (dimension_iff C norm (r.localNorm N) one st irr
      (open_class_kernel (div := div) st) odd small).mpr
    exact fixed_norm_kernel (H := principalSubgroup D) (ν := r.localNorm N) st irr
      (fun g _ hu => principal_conjugate g hu) hf nf fix
  intro h V cv div fin a f cusp nf cent moved
  let π := localAction (G) K₂ div.normalizes
  have : Finite π.range := finite_action _
  obtain ⟨W,sub,ne,st,irr,detect⟩ := simple_detects π nf {d | d ∈ principalUnits D ∧ r.localNorm N d = 1}
  have hf : cyclic π f ≤ cuspSpace (r := r) N (G) cv a := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact cusp_stable cv a (squareFactors_range B P.diagonal) div g _ cusp
  apply h V cv div a W (sub.trans hf) ne st irr (fun _ hw => central_cyclic P div (sub hw) cent)
  apply lt_of_not_ge
  intro dim
  have fix := (dimension_iff C norm (r.localNorm N) one st irr
    (open_class_kernel (div := div) st) odd small).mp dim
  exact moved fun g hg one => detect (fun z hz d hd => fix z hz d hd.1 hd.2) g ⟨hg,one⟩

end
end ACSP.LocalGroups
