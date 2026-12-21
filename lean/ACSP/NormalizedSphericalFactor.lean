import ACSP.SphericalTensorLine

/-! # Normalized unramified induction for a spherical local factor -/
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


variable {Y : Type} [AddCommGroup Y] [Module (PadicAlgCl 2) Y]
    {τ : L.G v →* Y ≃ₗ[PadicAlgCl 2] Y} (M : Standard L v (N.n v))

def halfAbsolute (v : Pl) (s : K₂ˣ) : (v.adicCompletion F)ˣ →* K₂ˣ where
  toFun a := s ^ WithZero.log (Valued.v a.val)
  map_one' := by simp
  map_mul' a b := by
    rw [Units.val_mul,map_mul,WithZero.log_mul (Valued.v.ne_zero_iff.mpr a.ne_zero)
      (Valued.v.ne_zero_iff.mpr b.ne_zero),zpow_add]

def UnramifiedInduction (τ : L.G v →* Y ≃ₗ[K₂] Y)
    (s : K₂ˣ) (χ ξ : (v.adicCompletion F)ˣ →* K₂ˣ) : Prop :=
  (∀ u : (v.adicCompletion F)ˣ, Valued.v u.val = 1 → χ u = 1 ∧ ξ u = 1) ∧
  ∃ f : Y →ₗ[K₂] (GL (Fin 2) (v.adicCompletion F) → K₂),
    Function.Injective f ∧
    (∀ h y g, f (τ (M.chart h) y) g = f y (g*h)) ∧
    ∀ (b : GL (Fin 2) (v.adicCompletion F)) (a d : (v.adicCompletion F)ˣ), b.val 1 0 = 0 → b.val 0 0 = a.val → b.val 1 1 = d.val →
      ∀ y g, f y (b*g) =
        ((halfAbsolute v s a * χ a).val * ((halfAbsolute v s d)⁻¹ * ξ d).val) * f y g

theorem normalized_spherical (T : BorelTest M.chart.toMonoidHom τ)
    (ir : ∀ V, Stable τ V → V ≠ ⊥ → V = ⊤)
    (ex : ∃ w ∈ fixedSpace τ (L.K v).toSubgroup, w ≠ 0) (s : K₂ˣ) :
    UnramifiedInduction (N := N) M τ s ((halfAbsolute v s)⁻¹ * T.α)
      (halfAbsolute v s * T.β) := by
  let O := v.adicCompletionIntegers F
  constructor
  · intro u hu
    obtain ⟨x,hx,nx⟩ := ex
    have split (h : L.G v) : ∃ g, ∃ a : L.G v, h = M.chart.toMonoidHom g * a ∧
        ∀ c, Commute a (M.chart.toMonoidHom c) := by
      obtain ⟨g,rfl⟩ := M.chart.surjective h
      exact ⟨g,1,(mul_one _).symm,fun _ => Commute.one_left _⟩
    have inv : Valued.v (u⁻¹).val ≤ 1 := by
      rw [Units.val_inv_eq_inv_val,map_inv₀,hu,inv_one]
    obtain ⟨ha,hb⟩ := T.unramified ir O.mem_or_inv_mem split nx
      (fun c hc => hx _ ((M.integral c).mpr hc)) u hu.le inv
    simp [halfAbsolute,hu,ha,hb]
  let f : Y →ₗ[K₂] (GL (Fin 2) (v.adicCompletion F) → K₂) :=
    LinearMap.pi (fun g => T.f.comp (τ (M.chart g)).toLinearMap)
  refine ⟨f,?_,?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro y zero
    apply detects T.nz ir
    intro h
    obtain ⟨g,rfl⟩ := M.chart.surjective h
    exact congrFun zero g
  · intro h y g
    change T.f (τ (M.chart g) (τ (M.chart h) y)) = T.f (τ (M.chart (g*h)) y)
    rw [map_mul,map_mul,LinearEquiv.mul_apply]
  intro b a d z e h y g
  change T.f (τ (M.chart (b*g)) y) = _
  rw [map_mul,map_mul,LinearEquiv.mul_apply]
  simp only [MonoidHom.mul_apply,MonoidHom.inv_apply,mul_inv_cancel_left,inv_mul_cancel_left]
  exact T.upper b a d z e h _

end
end ACSP.LocalGroups
