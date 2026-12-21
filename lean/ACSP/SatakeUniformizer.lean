import ACSP.CuspidalPolynomial

/-! # The same polynomial for every choice of uniformizer -/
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


open ClassSet.Neighbor
variable {X : Type} [AddCommGroup X] [Module K₂ X]
    {σ : L.H →* X ≃ₗ[K₂] X} {ρ : Galois F →* GL (Fin 2) K₂}
    {v : HeightOneSpectrum (𝓞 F)}

variable (sm : Smooth σ) (ad : Admissible σ) (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)
    (ne : v ≠ p) (odd : AwayFromTwo v) (h : Nonempty (Standard L v (N.n v)))
    (sp : ∃ x : X, x ≠ 0 ∧ ∀ g ∈ L.K v, σ ((L.factor v).incl g) x = x)

theorem satake_uniformizer
    (T : BorelTest (Norms.embedGL (N := N) h.some) σ)
    (π : (v.adicCompletion F)ˣ) (hv : Valued.v π.val = WithZero.exp (-1 : ℤ)) :
    satakePolynomial (N := N) sm ad irr ne odd h sp =
      (Polynomial.X - Polynomial.C ((v.asIdeal.absNorm : K₂) * (T.α π).val)) *
      (Polynomial.X - Polynomial.C (T.β π).val) := by
  have uq := unique_satake (N := N) sm ad irr ne odd h sp
  apply uq.unique uq.exists.choose_spec
  refine ⟨T,?_⟩
  let a := (Standard.exists_uniformizer v (F := F)).choose
  have ha : Valued.v a.val = WithZero.exp (-1 : ℤ) :=
    (Standard.exists_uniformizer v (F := F)).choose_spec
  let u := π * a⁻¹
  have val : Valued.v u.val = 1 := by
    unfold u
    rw [Units.val_mul,Units.val_inv_eq_inv_val,map_mul,map_inv₀,hv,ha,
      mul_inv_cancel₀ WithZero.exp_ne_zero]
  have inv : Valued.v (u⁻¹).val ≤ 1 := by
    rw [Units.val_inv_eq_inv_val,map_inv₀,val,inv_one]
  let O := v.adicCompletionIntegers F
  let i := Norms.embedGL (N := N) h.some
  obtain ⟨x,nx,fix⟩ := sp
  have int (g) (hg : integralGL O.toSubring g) : σ (i g) x = x :=
    fix _ ((h.some.integral g).mpr hg)
  have split (g : L.H) : ∃ m, ∃ b : L.H, g = i m * b ∧ ∀ z, Commute b (i z) := by
    obtain ⟨m,hm⟩ := h.some.chart.surjective ((L.factor v).proj g)
    refine ⟨m,(i m)⁻¹*g,(mul_inv_cancel_left _ _).symm,fun z => ?_⟩
    apply Commute.symm
    apply (L.factor v).apart
    change (L.factor v).proj (((L.factor v).incl (h.some.chart m))⁻¹*g) = 1
    rw [map_mul,map_inv,(L.factor v).left,hm,inv_mul_cancel]
  obtain ⟨hα,hβ⟩ := T.unramified irr O.mem_or_inv_mem split nx int u val.le inv
  have eq : π = u * a := (inv_mul_cancel_right π a).symm
  dsimp only
  rw [eq,map_mul T.α,map_mul T.β,hα,hβ,one_mul,one_mul]

end
end ACSP.LocalGroups
