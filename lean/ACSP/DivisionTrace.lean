import ACSP.DivisionHeckePull

/-! # A common Frobenius eigenvalue system determines the full trace -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset Weil
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)} {R : Reciprocity F}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    {K : Type} [Field K] [CharZero K]
local notation "Y" => Classes Γ V.toSubgroup → K
local notation "K₂" => PadicAlgCl 2
local notation "S" => principalUnits D
local notation "ν" => r.localNorm N
local notation "Pl" => HeightOneSpectrum (𝓞 F)


namespace AutomorphicForms
variable {cv : IsCompact (V : Set L.H)} (E : AutomorphicForms N R Γ p r (r.localNorm N)
    (principalUnits D) cv)

theorem trace_eq (ord : N.StandardAlmostEverywhere) (cp : IsCompact (U : Set L.H))
    (i j : E.I) (agree : ∀ q : N.primes U p r.v,
      (E.ρ i (R.frob q.val)).val.trace = (E.ρ j (R.frob q.val)).val.trace)
    (g : Galois F) : (E.ρ i g).val.trace = (E.ρ j g).val.trace := by
  have ct (l : E.I) : Continuous (fun x => (E.ρ l x).val.trace) := by
    simp only [Matrix.trace_fin_two]
    exact (E.cont l 0 0).add (E.cont l 1 1)
  have conj (l : E.I) {x y : Galois F} (c : IsConj x y) :
      (E.ρ l y).val.trace = (E.ρ l x).val.trace := by
    have tr {a b : GL (Fin 2) K₂} (hc : IsConj a b) : b.val.trace = a.val.trace := by
      obtain ⟨u,rfl⟩ := isConj_iff.mp hc
      rw [Units.val_mul,trace_mul_comm,Units.val_mul,← Matrix.mul_assoc,
        ← Units.val_mul,inv_mul_cancel,Units.val_one,Matrix.one_mul]
    exact tr ((E.ρ l).map_isConj c)
  have dense := R.toFrobeniusPlaces.dense (Norms.good_cofinite ord cp p r.v)
  refine closure_minimal ?_ (isClosed_eq (ct i) (ct j)) (dense g)
  rintro x ⟨v,hv,c⟩
  exact (conj i c).symm.trans ((agree ⟨v,hv⟩).trans (conj j c))

end AutomorphicForms
end
end ACSP.LocalGroups
