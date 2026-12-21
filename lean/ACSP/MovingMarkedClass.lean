import ACSP.OrdinaryClassComparison
import ACSP.CyclicComparison

/-! # The odd division case on a single class set, using ordinary Hecke operators -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain ClassSet DoubleCoset Weil OddDivision Picard
open Hecke FiniteIdeles Matrix
open scoped NumberField.AdeleRing
open Hermitian Hermitian.QuaternionModel
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    {k : Type} [Field k] [CharP k 2] {cv : IsCompact (V : Set L.H)} {div : DivisionLevel r.factor V.toSubgroup}
variable [Fintype (Classes Γ V.toSubgroup)] {R : Reciprocity F}
    (sq : SquareFactors Γ) {d : Dˣ}

variable {T K₀ : Type} [Group T] [TopologicalSpace T] [Field K₀] [TopologicalSpace K₀]
    {e : T →* L.H} {i : Sp.Line.SL K₀ →* T} {u : T} {Δ : Subgroup T}
    {χ : 𝔸ᶠ[F]ˣ →* Hecke.C2} [IsUltrametricDist D]
    [Group.IsPerfect (Sp.Line.SL K₀)]
    [IsSimpleGroup (Sp.Line.SL K₀ ⧸ Subgroup.center (Sp.Line.SL K₀))]
    {Y : Type} [AddCommGroup Y] [Module k Y]
    (ord : N.StandardAlmostEverywhere)
local notation "g₀" => r.factor.incl d

include sq ord in
theorem MovingConstituents.marked_fixed (s : Split N K₀) (χ₀ : Associated R χ)
    (σ : order (PadicAlgCl 2) →+* k) (sur : Function.Surjective σ)
    (h : MovingConstituents N R Γ s.v r cv div)
    (atSL : ∀ g, s.factor.incl (SpecialLinearGroup.toGL g) = e (i g))
    (triv : ∀ x ∈ V, s.factor.proj x = 1 → normSign N.ν χ x = false)
    (sgn : Sign e Γ (normSign N.ν χ)) (apart : ∀ g, u*i g = i g*u)
    (ram : ∃ g ∈ R.inertia s.v, bit (χ₀.η g) = true)
    {l : ℕ} (prime : l.Prime) (odd : Odd l) (over : (l : 𝓞 F) ∈ r.v.asIdeal)
    (small : ‖(l:D)‖ < 1) (eq : g₀ = e u) (hd : d ∈ principalUnits D)
    (one : r.localNorm N d = 1) (ap : Approximation e i Δ Γ)
    {ω : Bool → Sp.Line.SL K₀ →* Y ≃ₗ[k] Y} (pair : Marks.Pair K₀ ω)
    (x : Classes Γ V.toSubgroup → k)
    (marks : ∀ a, Marks.ComesFrom (action k (e.comp i)) (ω a)
      (ClassSet.project k (normSign N.ν χ) a (pullClass Γ V.toSubgroup k x))) :
    translate k Γ V.toSubgroup (e u) x = x := by
  obtain ⟨n,period,hn⟩ := principal_period (U := V.toSubgroup) odd small hd r.inc V.isOpen
  have normal := div.normalizes d
  rw [eq] at hn normal
  let H := Norms.operator (N := N) (p := s.v) (r := r.v) cv
  refine ordinary_class_fixed pair ap V.isOpen sgn apart normal period hn
    (fun q => (H q).S) (fun q => bit (χ₀.η (R.frob q.val))) (fun q => (H q).representatives)
    ?_ ?_ ?_ ?_ ?_ x marks
  · intro q z hz
    rw [← eq]
    exact (H q).away (L.disjoint q.property.second (r.chart d)) hz
  · intro q g z hz
    rw [← atSL]
    exact (H q).away (L.disjoint q.property.first (s.chart (SpecialLinearGroup.toGL g))) hz
  · intro q z hz
    exact ((H q).sign sgn (fun x hx => s.unramified r triv q _ (q.property.full.proj x hx)) hz).trans
      (Split.sign_at_good (p := s) (r := r) χ₀ triv cv q)
  · rw [← eq]
    exact h.paired sq σ sur hd one χ₀.η χ₀.lc ram (Norms.good_cofinite ord cv s.v r.v)
  · intro y kill
    rw [← eq]
    exact h.fixed_joint σ sq ord prime odd over sur hd one kill

end
end ACSP.LocalGroups
