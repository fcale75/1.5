import ACSP.GaussScalar

/-! # The nonzero scalar on the conductor shell -/
namespace ACSP.OddDivision
open NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel ClassSet Picard
open WithZero FiniteIdeles IsLocalRing
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] [StarRing D] [Algebra (v.adicCompletion F) D]
    (C : QuaternionModel (v.adicCompletion F) D) {k : Type} [Field k]
local notation "K" => v.adicCompletion F
local notation "O" => v.adicCompletionIntegers F

open Weil
variable {E : Type} [AddCommGroup E] [Module k E] {τ : Dˣ →* E ≃ₗ[k] E}
    {x : E} {l : E →ₗ[k] k} {d : Dˣ}
    (norm : ∀ u, ‖u‖ = C.absolute u)

variable {ψ : v.adicCompletion F →+ Additive kˣ} {a : ℕ} {δ : ℝ}
local notation "Ψ" => traceCharacter C ψ

theorem reducedTrace_cyclic (x y : D) : reducedTrace C (x*y) = reducedTrace C (y*x) := by
  have e (u : D) : reducedTrace C u = (C.equiv u).re + (C.equiv u).re := by
    have h := congrArg (fun t => (C.equiv t).re) (reducedTrace_scalar C u)
    simpa [C.conj] using h
  rw [e,e,map_mul,map_mul,QuaternionAlgebra.re_mul,QuaternionAlgebra.re_mul]
  ring

theorem trace_cyclic (ψ : v.adicCompletion F →+ Additive kˣ) (u w : D) :
    traceCharacter C ψ (u*w) = traceCharacter C ψ (w*u) :=
  congrArg ψ (reducedTrace_cyclic C u w)

variable [IsUltrametricDist D] [ProperSpace D] [CharZero k] [IsAlgClosed k]
    [Nontrivial E] [FiniteDimensional k E]
    (irr : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤)

include irr in
omit [ProperSpace D] in
theorem supported_scalar (hp : PrimitiveLocal (F := F) (v := v) (k := k) ψ)
    (expn : FourierExponent C τ a) :
    ∃ c : kˣ, ∃ z : Dˣ, z.val ∈ shell C a ∧ ∃ (δ : ℝ) (S : UnitReps D δ),
      Resolves (Ψ) τ z δ ∧ ∀ x, shellSum (Ψ) τ S z x = ((Fintype.card S.I : k) * c.val) • x := by
  obtain ⟨x,nx⟩ := exists_ne (0 : E)
  obtain ⟨l,hl⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff k x).mp nx)
  obtain ⟨⟨y,hy⟩,hs⟩ := expn ψ hp x l hl
  have mem := hs y hy
  have ny : y ≠ 0 := by
    intro eq
    have h : Valued.v (C.nrd y) = exp (a : ℤ) := mem
    rw [eq,(C.nrd_eq_zero _).mpr rfl,map_zero] at h
    exact exp_ne_zero h.symm
  let z := Units.mk0 y ny
  obtain ⟨r,S,pos,le,ker,triv,nz⟩ := hy
  have res : Resolves (Ψ) τ z r := Resolves.of_pairs pos le ker triv
  obtain ⟨b,hb⟩ := shellSum_scalar irr res S (trace_cyclic C ψ)
  have nb : b ≠ 0 := by
    intro h
    have e := shellSum_coefficient (χ := Ψ) (τ := τ) (y := z) S (τ z⁻¹ x) l
    rw [hb,h,zero_smul,map_zero,← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one] at e
    exact nz e.symm
  refine ⟨Units.mk0 (b / Fintype.card S.I) (div_ne_zero nb S.card_ne),z,mem,r,S,res,fun t => ?_⟩
  rw [hb,Units.val_mk0,mul_div_cancel₀ _ S.card_ne]

/-- The multiplicative Haar measure gives the integral units mass one. -/
def GaussLaw (ψ : v.adicCompletion F →+ Additive kˣ) (τ : Dˣ →* E ≃ₗ[k] E)
    (a : ℕ) (c : kˣ) : Prop :=
  ∀ (y : Dˣ) (δ : ℝ) (S : UnitReps D δ), Resolves (traceCharacter C ψ) τ y δ →
    (y.val ∈ shell C a → ∀ x, shellSum (traceCharacter C ψ) τ S y x =
      ((Fintype.card S.I : k) * c.val) • x) ∧
    (y.val ∉ shell C a → ∀ x, shellSum (traceCharacter C ψ) τ S y x = 0)

include norm irr in
theorem gauss_law (odd : AwayFromTwo v)
    (hp : PrimitiveLocal (F := F) (v := v) (k := k) ψ) (last : LastUnit τ d)
    (expn : FourierExponent C τ a) : ∃ c, GaussLaw C ψ τ a c := by
  obtain ⟨c,z,hz,r,T,res,sc⟩ := supported_scalar C irr hp expn
  refine ⟨c,fun y δ S hy => ⟨fun h => ?_,fun h t => ?_⟩⟩
  · have same : ‖y.val‖ = ‖z.val‖ := by
      rw [norm,norm,absolute,absolute]
      have e : Valued.v (C.nrd y.val) = Valued.v (C.nrd z.val) :=
        Eq.trans h (Eq.symm hz)
      congr 1
      rw [le_antisymm_iff,Valued.toNormedField.norm_le_iff,Valued.toNormedField.norm_le_iff,e]
      exact ⟨le_rfl,le_rfl⟩
    exact shellSum_transfer T S res hy same sc
  rw [← Module.forall_dual_apply_eq_zero_iff k]
  intro l
  rw [shellSum_coefficient]
  by_contra nz
  obtain ⟨s,_,lev⟩ := last_exponent C norm last
  have ea := FourierExponent.unique C expn (exponent_of_level C norm irr last odd lev)
  rw [ea] at h
  exact h (fourier_shell C norm odd hp last irr lev
    (x := τ y t) (l := l) ⟨δ,S,hy.pos,hy.le,hy.ker,hy.pair,nz⟩)

end
end ACSP.OddDivision
