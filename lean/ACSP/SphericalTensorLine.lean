import ACSP.SmoothTensorFactor
import ACSP.SatakeUniformizer

/-! # The spherical line in the actual local tensor factor -/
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

theorem restrict_borel (T : BorelTest (Norms.embedGL (N := N) M) σ)
    (cover : copies (L.factor v) σ τ = ⊤) :
    ∃ D : BorelTest M.chart.toMonoidHom τ, D.α = T.α ∧ D.β = T.β := by
  obtain ⟨l,eq,nz⟩ : ∃ l : Y →ₗ[K₂] X, (∀ g y, l (τ g y) = σ ((L.factor v).incl g) (l y)) ∧
      T.f.comp l ≠ 0 := by
    by_contra! no
    have sub : copies (L.factor v) σ τ ≤ T.f.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l,_,eq,y,rfl⟩
      exact DFunLike.congr_fun (no l eq) y
    exact T.nz (LinearMap.ext fun y => sub (by rw [cover]; trivial))
  refine ⟨⟨T.f.comp l,nz,T.α,T.β,?_⟩,rfl,rfl⟩
  intro g a b z ha hb y
  rw [LinearMap.comp_apply,eq]
  exact T.upper g a b z ha hb _

theorem spherical_line (T : BorelTest M.chart.toMonoidHom τ)
    (irr : ∀ V, Stable τ V → V ≠ ⊥ → V = ⊤)
    (ex : ∃ w ∈ fixedSpace τ (L.K v).toSubgroup, w ≠ 0) :
    Module.finrank K₂ (fixedSpace τ (L.K v).toSubgroup) = 1 := by
  let O := v.adicCompletionIntegers F
  let W := fixedSpace τ (L.K v).toSubgroup
  let f := T.f.comp W.subtype
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro w zero
    apply Subtype.ext
    apply detects T.nz irr
    intro h
    obtain ⟨m,rfl⟩ := M.chart.surjective h
    obtain ⟨b,c,e,hc,z,d₀,d₁⟩ := upper_decomposition O.mem_or_inv_mem m
    rw [e,map_mul,map_mul,LinearEquiv.mul_apply,w.property _ ((M.integral c).mpr hc)]
    exact (T.upper b (Units.mk0 _ d₀) (Units.mk0 _ d₁) z rfl rfl w.val).trans
      (by rw [show T.f w.val = 0 from zero,mul_zero])
  obtain ⟨x,hx,nx⟩ := ex
  have nt : Nontrivial W := ⟨⟨x,hx⟩,0,fun h => nx (congrArg Subtype.val h)⟩
  have : FiniteDimensional K₂ W := FiniteDimensional.of_injective f inj
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_self] at le
  exact le_antisymm le (show 0 < Module.finrank K₂ W from Module.finrank_pos)

end
end ACSP.LocalGroups
