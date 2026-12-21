import ACSP.EigenSupport
import ACSP.DivisionTrace

/-! # Descending the Galois representation from a normalized level -/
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


set_option maxHeartbeats 800000 in
theorem OnlyAt.descend (h : OnlyAt r V U) (ord : N.StandardAlmostEverywhere)
    (cp : IsCompact (U : Set L.H)) {cv : IsCompact (V : Set L.H)}
    (E : AutomorphicForms N R Γ p r ν S cv)
    (f : Classes Γ U.toSubgroup → K₂) (nz : f ≠ 0)
    (a : N.primes U p r.v → K₂)
    (eig : ∀ q, hecke K₂ Γ U.toSubgroup (Norms.operator cp q).S f = a q • f) :
    Attached N R p r ν S cp E.recip f := by
  let x := f ∘ forgetLevel Γ V.toSubgroup U.toSubgroup
  let P := pullClass Γ V.toSubgroup K₂
  have eq : P x = pullClass Γ U.toSubgroup K₂ f := by
    funext z
    exact congrArg f (forgetLevel_mk h.le z)
  have hx : x ≠ 0 := by
    intro z
    rw [z,map_zero] at eq
    exact nz (pullClass_injective (eq.symm.trans (map_zero _).symm))
  obtain ⟨J,m,b,eb⟩ := E.basis
  have tr (i : J) (hi : b.repr x i ≠ 0) (q : N.primes U p r.v) :
      a q = (E.ρ (m i) (R.frob q.val)).val.trace := by
    apply EigenSupport.coefficient b (hecke K₂ Γ V.toSubgroup (Norms.operator cv (h.good q)).S)
      (fun j => (E.ρ (m j) (R.frob q.val)).val.trace) _ _ hi
    · intro j
      rw [eb]
      exact E.eigen (m j) (h.good q)
    · unfold x
      rw [h.pull cp cv q f,eig q]
      rfl
  obtain ⟨i,hi⟩ := EigenSupport.nonempty b hx
  refine ⟨E.ρ (m i),E.cont _,E.unram _,fun q => ?_,?_⟩
  · rw [← tr i hi q]
    exact eig q
  let M := matching r.factor.incl ν S E.recip (fun g => (E.ρ (m i) g.val).val.trace)
  change pullClass Γ U.toSubgroup K₂ f ∈ M
  rw [← eq]
  change x ∈ M.comap P
  apply EigenSupport.mem b
  intro j hj
  have same : (fun g : R.wild r.v => (E.ρ (m i) g.val).val.trace) =
      fun g => (E.ρ (m j) g.val).val.trace :=
    funext fun g => E.trace_eq ord cp _ _ (fun q => (tr i hi q).symm.trans (tr j hj q)) g.val
  rw [eb]
  change P (E.f (m j)) ∈ M
  unfold M
  rw [same]
  exact E.local_trace (m j)

end
end ACSP.LocalGroups
