import ACSP.LargeGalois
import ACSP.LocalIsotypic

/-! # Passing from automorphic representations to class functions

The input concerns irreducible smooth admissible subquotients of
automorphic forms. At a division place we specify the local factor by
requiring that its copies span the restriction.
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

def AutomorphicGalois (r : L.Place Dˣ) : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module K₂ X] (σ : L.H →* X ≃ₗ[K₂] X),
    Nontrivial X → Nonempty (Occurrence (G) σ) → Smooth σ → Admissible σ →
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
        ¬ WildReciprocity.Scalar (R) r.v ρ

set_option maxHeartbeats 2000000 in
theorem AutomorphicGalois.large (hd : B.definite) (norm : B.NormTheorem)
    (compact : CompactSpace (N.ν.ker ⧸ P.normOne.range))
    (forms : AutomorphicGalois P r) : LargeGalois P r := by
  intro V cv div fin a W π sub ne st irr cent large
  obtain ⟨f,hf,nf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have nx : pullClass (G) V.toSubgroup K₂ f ≠ 0 := fun e =>
    nf (pullClass_injective (e.trans (map_zero _).symm))
  obtain ⟨Q⟩ := exists_simple (regular L.H K₂) _ nx
  let M := occurrence Q V.isOpen
  have sm := M.smooth_target
  have ad := M.admissible (fun U => P.finite_at_level compact hd norm U r.v)
  obtain ⟨l,inj,hit,eq⟩ := survival div.normalizes Q hf nf st irr
  have sn := local_smooth r.inc sm l inj eq
  have nz : l ⟨f,hf⟩ ≠ 0 := hit.symm ▸ (show imageVector Q ≠ 0 from Q.nz)
  have span := local_isotypic (v := r.factor) Q.irreducible l inj eq _ nz
  have char : ∀ u, ∃ c : K₂ˣ, ∀ x, Q.σ (P.scalar u) x = c.val • x := by
    intro u
    obtain ⟨b,hb⟩ := cent _ hf u
    exact ⟨b,central_action Q (fun x => (Subgroup.mem_center_iff.mp (P.central ⟨u,rfl⟩) x).symm) hb⟩
  obtain ⟨ρ,ct,good,wild⟩ := forms Q.σ ⟨⟨imageVector Q,0,Q.nz⟩⟩ ⟨M⟩ sm ad Q.irreducible char
    (Shear.restrict π W st) sn (restrict_simple st irr) large span
  have fixed : imageVector Q ∈ fixedSpace Q.σ V.toSubgroup := image_fixed Q
  have h q := good V cv q ⟨_,fixed,Q.nz⟩
  refine ⟨ρ,ct,?_,fun q => (h q).1,wild⟩
  intro q
  exact smul_left_injective K₂ (show imageVector Q ≠ 0 from Q.nz)
    ((image_hecke Q (Norms.operator cv q).representatives ((sub hf).2 q)).symm.trans
      ((h q).2 _ fixed))

end
end ACSP.LocalGroups
