import ACSP.CuspidalParameters
import ACSP.SplitStandard

/-! # A basis for the two split places from the cuspidal attachments

For a function of the reduced norm we assign the trivial representation.
The trace identity is asserted only on left differences, where both sides
are zero. The local action still factors through the determinant.
-/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel Sp.Line OddDivision
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)} {R : Reciprocity F}
    {K : Type} [Field K] [TopologicalSpace K] {r : Split N K} {O : Subring K} {m : ℕ}
    {cp : IsCompact (U : Set L.H)} {cv : IsCompact (V : Set L.H)}
local notation "K₂" => PadicAlgCl 2
local notation "O₂" => order (PadicAlgCl 2)
local notation "Pl" => HeightOneSpectrum (𝓞 F)

def SplitTrace (N : Norms (F := F) L) (R : Reciprocity F) (p : Pl) (r : Split N K)
    (O : Subring K) (m : ℕ) (cp : IsCompact (U : Set L.H))
    (f : Classes Γ U.toSubgroup → K₂) : Prop :=
  ∃ ρ : Galois F →* GL (Fin 2) (order (PadicAlgCl 2)),
    (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧ R.inertia p ≤ ρ.ker ∧
    (∀ (q : N.primes U p r.v) (t : N.ν.ker),
      classDiff Γ U.toSubgroup K₂ t.val (hecke K₂ Γ U.toSubgroup (Norms.operator cp q).S f) =
        ((ρ (R.frob q.val)).val.trace).val • classDiff Γ U.toSubgroup K₂ t.val f) ∧
    (∀ n : ℕ, (∀ g ∈ R.wild r.v,
      GeneralLinearGroup.scalar _ (GeneralLinearGroup.det (ρ g) ^ n) * ρ g = 1) →
      f ∘ DoubleCoset.mk Γ U.toSubgroup ∈
        twistedDepth r.factor.incl GeneralLinearGroup.det (principalGL O m) K₂)

variable {f : Classes Γ U.toSubgroup → PadicAlgCl 2}
    {recip : R.wild r.v →* Kˣ}

theorem Attached.split_trace
    (h : Attached N R p r.toPlace GeneralLinearGroup.det (principalGL O m) cp recip f) :
    SplitTrace N R p r O m cp f := by
  obtain ⟨ρ,ct,unr,eig,match₀⟩ := h
  let M := integralModel ρ ct
  refine ⟨M.τ,M.cont,unr.trans M.kernel.ge,?_,?_⟩
  · intro q t
    rw [M.trace,eig,map_smul]
  intro n sc
  have eq : (fun g : R.wild r.v => (order K₂).subtype ((M.τ.comp
      (R.wild r.v).subtype g).val.trace)) = (fun g => (ρ g.val).val.trace) :=
    funext fun g => M.trace g.val
  rw [← eq] at match₀
  exact matching_twisted (j := r.factor.incl) (ν := GeneralLinearGroup.det)
    (S := principalGL O m) (recip := recip) (ρ := M.τ.comp (R.wild r.v).subtype)
    (order K₂).subtype n (fun g => sc g.val g.property) match₀

theorem NormForm.split_trace {χ : 𝔸ᶠ[F]ˣ →* (PadicAlgCl 2)ˣ} (h : NormForm N χ f) :
    SplitTrace N R p r O m cp f := by
  refine ⟨1,fun _ _ => continuous_const,fun _ _ => MonoidHom.mem_ker.mpr rfl,?_,?_⟩
  · intro q t
    have z : classDiff Γ U.toSubgroup K₂ t.val f = 0 := by
      funext x
      change f (DoubleCoset.mk Γ U.toSubgroup (t.val*x)) - f (DoubleCoset.mk Γ U.toSubgroup x) = 0
      rw [h,h,map_mul,MonoidHom.mem_ker.mp t.property,one_mul,sub_self]
    rw [h.eigen_at,map_smul,z,smul_zero,smul_zero]
  intro n sc
  let ρ : R.wild r.v →* GL (Fin 2) (order K₂) := 1
  exact matching_twisted (j := r.factor.incl) (ν := GeneralLinearGroup.det)
    (S := principalGL O m) (recip := (1 : R.wild r.v →* Kˣ)) (ρ := ρ)
    (order K₂).subtype n (fun g => sc g.val g.property)
    (h.local_action (LocalNormMap.split r) _ _ _)

variable {t : ℕ} [Fact t.Prime] {s : Split N ℚ_[t]}

theorem Split.CuspidalAt.trace_span
    (h : s.CuspidalAt R Γ r.toPlace GeneralLinearGroup.det (principalGL O m))
    (sq : SquareFactors Γ) [Fintype (Classes Γ U.toSubgroup)]
    (full : ∀ g, integralGL (PadicInt.subring t) g → s.factor.incl g ∈ U) :
    Submodule.span K₂ {f : Classes Γ U.toSubgroup → K₂ | SplitTrace N R s.v r O m cp f} = ⊤ := by
  obtain ⟨rec,attach⟩ := h U cp full
  apply Norms.separate (N := N) (p := s.v) (r := r.v) cp sq
  · rintro f ⟨χ,hχ⟩
    exact Submodule.subset_span hχ.split_trace
  intro x ne orth a e
  exact Submodule.subset_span (attach x ne orth a e).split_trace

end
end ACSP.LocalGroups
