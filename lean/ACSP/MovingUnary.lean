import ACSP.MovingMarkedClass
import ACSP.Unary

/-! # Odd division units fix the unary image at a spherical level -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain ClassSet DoubleCoset Weil OddDivision Picard
open Generation Hecke FiniteIdeles Matrix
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
theorem MovingConstituents.unary_at_level (s : Split N K₀) (χ₀ : Associated R χ)
    (σ : order (PadicAlgCl 2) →+* k) (sur : Function.Surjective σ)
    (h : MovingConstituents N R Γ s.v r cv div)
    (atSL : ∀ g, s.factor.incl (SpecialLinearGroup.toGL g) = e (i g))
    (triv : ∀ x ∈ V, s.factor.proj x = 1 → normSign N.ν χ x = false)
    (sgn : Sign e Γ (normSign N.ν χ)) (apart : ∀ g, u*i g = i g*u)
    (ram : ∃ g ∈ R.inertia s.v, bit (χ₀.η g) = true)
    {l : ℕ} (prime : l.Prime) (odd : Odd l) (over : (l : 𝓞 F) ∈ r.v.asIdeal)
    (small : ‖(l:D)‖ < 1) (eq : g₀ = e u) (hd : d ∈ principalUnits D)
    (one : r.localNorm N d = 1) (ap : Approximation e i Δ Γ)
    {ω : Sp.Line.SL K₀ →* Y ≃ₗ[k] Y} {θ : Bool → Sp.Line.SL K₀ ≃* Sp.Line.SL K₀}
    {H : Subgroup (Sp.Line.SL K₀)} (pair : Marks.Pair K₀ (twists ω θ))
    (conj : Conjugations e V.toSubgroup i H (normSign N.ν χ) θ)
    {φ : Y} (gen : Cyclic ω φ) (ball : ∀ a ∈ H, ω a φ = φ)
    (f : Y →ₗ[k] T → k) (eqv : ∀ g y t, f (ω g y) t = f y (t*i g))
    {x : L.H → k} (ex : Extends e Γ V.toSubgroup (f φ) x) :
    ∀ y t, f y (t*u) = f y t := by
  let v : Classes Γ V.toSubgroup → k := fun c => x c.out
  have pull : pullClass Γ V.toSubgroup k v = x := by
    funext z
    obtain ⟨γ,hγ,w,hw,hz⟩ := mk_out_eq_mul Γ V.toSubgroup z
    change x (DoubleCoset.mk Γ V.toSubgroup z).out = x z
    rw [hz,ex.invariant hγ hw]
  have fixed := h.marked_fixed sq ord s χ₀ σ sur atSL triv sgn apart ram prime odd over
    small eq hd one ap pair v (by rw [pull]; exact marked sgn conj gen ball f eqv ex)
  apply propagate gen apart f eqv
  intro t
  have normal := div.normalizes d
  rw [eq] at normal
  have val := congrFun fixed (DoubleCoset.mk Γ V.toSubgroup (e t))
  rw [translate_apply normal,← map_mul] at val
  change pullClass Γ V.toSubgroup k v (e (t*u)) = pullClass Γ V.toSubgroup k v (e t) at val
  rwa [pull,ex.restrict,ex.restrict] at val

end
end ACSP.LocalGroups
