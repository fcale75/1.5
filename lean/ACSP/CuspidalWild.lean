import ACSP.MovingWild
import ACSP.CuspidalDepth

/-! # Wild ramification from the untwisted local comparison

Use only infinite-dimensional automorphic representations with local
factor of dimension greater than two. At good primes record the scalar
Hecke operator as well as the trace. No assertion about the wild image
in the projective group is part of this hypothesis.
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

def CuspidalWild (r : L.Place Dˣ) : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module K₂ X] (σ : L.H →* X ≃ₗ[K₂] X),
    (¬ FiniteDimensional K₂ X) → Nonempty (Occurrence (G) σ) → Smooth σ → Admissible σ →
    (∀ Z, Stable σ Z → Z ≠ ⊥ → Z = ⊤) →
    (∀ u, ∃ c : K₂ˣ, ∀ x, σ (P.scalar u) x = c.val • x) →
    ∀ {E : Type} [AddCommGroup E] [Module K₂ E] [FiniteDimensional K₂ E]
      (τ : Dˣ →* E ≃ₗ[K₂] E), Smooth τ →
      (∀ Z, Stable τ Z → Z ≠ ⊥ → Z = ⊤) →
      2 < Module.finrank K₂ E → copies r.factor σ τ = ⊤ →
      ∃ ρ : Galois F →* GL (Fin 2) K₂,
        (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
        (∀ (V : OpenSubgroup L.H) (cv : IsCompact (V : Set L.H)) (q : N.primes V r.v r.v),
          (∃ x ∈ fixedSpace σ V.toSubgroup, x ≠ 0) →
          (R).inertia q.val ≤ ρ.ker ∧ ∀ y ∈ fixedSpace σ V.toSubgroup,
            ∑ g ∈ (Norms.operator cv q).S, σ g y = (ρ ((R).frob q.val)).val.trace • y) ∧
        (∀ (V : OpenSubgroup L.H) (cv : IsCompact (V : Set L.H)) (q : N.primes V r.v r.v),
          ∀ y ∈ fixedSpace σ V.toSubgroup,
            σ (P.scalar (N.ν (Norms.operator cv q).element)) y =
              (CentralTwist.centralChar ρ ((R).frob q.val)).val • y) ∧
        ¬ (R).wild r.v ≤ ρ.ker

open Arithmetic
variable [StarRing D] [NormedStarGroup D] [IsUltrametricDist D] [ProperSpace D]
    [alg : Algebra (r.v.adicCompletion F) D] (C : QuaternionModel (r.v.adicCompletion F) D)
    {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z)

set_option maxHeartbeats 3500000 in
theorem CuspidalWild.moving (norm : ∀ x, ‖x‖ = C.absolute x)
    (one : ∀ x, r.localNorm Z.norms x = 1 → C.normUnits x = 1)
    (hd : B.definite) (law : B.NormTheorem)
    {p : ℕ} (odd : Odd p) (small : ‖(p:D)‖ < 1)
    (forms : CuspidalWild J.points r) : MovingWild J.points r := by
  intro V cv div fin a x cusp nx cent moved
  let π := localAction J.points.diagonal.range K₂ div.normalizes
  have : Finite π.range := finite_action _
  obtain ⟨W,sub,ne,st,irr,detect⟩ := simple_detects π nx
    {d | d ∈ principalUnits D ∧ r.localNorm Z.norms d = 1}
  have hw : cyclic π x ≤ cuspSpace (r := r) Z.norms J.points.diagonal.range cv a := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact cusp_stable cv a (squareFactors_range B J.points.diagonal) div g _ cusp
  have large : 2 < Module.finrank K₂ W := by
    apply lt_of_not_ge
    intro dim
    have fix := (dimension_iff C norm (r.localNorm Z.norms) one st irr
      (open_class_kernel (div := div) st) odd small).mp dim
    exact moved fun g hg he => detect (fun z hz d hd => fix z hz d hd.1 hd.2) g ⟨hg,he⟩
  obtain ⟨f,hf,nf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have nx' : pullClass J.points.diagonal.range V.toSubgroup K₂ f ≠ 0 := fun e =>
    nf (pullClass_injective (e.trans (map_zero _).symm))
  obtain ⟨Q⟩ := exists_simple (regular L.H K₂) _ nx'
  let M := occurrence Q V.isOpen
  have sm := M.smooth_target
  have ad := M.admissible (fun U => J.points.finite_at_level J.compact_normOne hd law U r.v)
  obtain ⟨l,inj,hit,eq⟩ := survival div.normalizes Q hf nf st irr
  have sn := local_smooth r.inc sm l inj eq
  have nz : l ⟨f,hf⟩ ≠ 0 := hit.symm ▸ (show imageVector Q ≠ 0 from Q.nz)
  have span := local_isotypic (v := r.factor) Q.irreducible l inj eq _ nz
  have char : ∀ u, ∃ c : K₂ˣ, ∀ x, Q.σ (J.points.scalar u) x = c.val • x := by
    intro u
    obtain ⟨b,hb⟩ := cent u
    have hf' := cyclic_scalar J.points div (sub hf) u b.val hb
    exact ⟨b,central_action Q (fun x => (Subgroup.mem_center_iff.mp (J.points.central ⟨u,rfl⟩) x).symm) hf'⟩
  have : Nontrivial (cyclic (regular L.H K₂) (pullClass J.points.diagonal.range V.toSubgroup K₂ f) ⧸ Q.N) :=
    ⟨⟨imageVector Q,0,Q.nz⟩⟩
  have inf := infinite_at_division C norm (restrict_simple st irr) large J hd law M span
  obtain ⟨ρ,ct,good,scalar,wild⟩ := forms Q.σ inf ⟨M⟩ sm ad Q.irreducible char
    (Shear.restrict π W st) sn (restrict_simple st irr) large span
  have fixed : imageVector Q ∈ fixedSpace Q.σ V.toSubgroup := image_fixed Q
  have h q := good V cv q ⟨_,fixed,Q.nz⟩
  refine ⟨ρ,ct,?_,fun q => (h q).1,?_,wild⟩
  · intro q
    exact smul_left_injective K₂ (show imageVector Q ≠ 0 from Q.nz)
      ((image_hecke Q (Norms.operator cv q).representatives ((hw (sub hf)).2 q)).symm.trans
        ((h q).2 _ fixed))
  filter_upwards [Norms.good_cofinite (N := Z.norms) Z.ordinary cv r.v r.v] with v goodv
  let q : Z.norms.primes V r.v r.v := ⟨v,goodv⟩
  refine ⟨(h q).1,fun hv => ?_⟩
  let u := Z.norms.ν (Norms.operator cv q).element
  obtain ⟨b,hb⟩ := cent u
  have hf' := cyclic_scalar J.points div (sub hf) u b.val hb
  have e := central_action Q (fun t => (Subgroup.mem_center_iff.mp
    (J.points.central ⟨u,rfl⟩) t).symm) hf' (imageVector Q)
  exact hb.trans (congrArg (· • x) (smul_left_injective K₂
    (show imageVector Q ≠ 0 from Q.nz) (e.symm.trans (scalar V cv q _ fixed))))

end
end ACSP.LocalGroups
