import ACSP.DivisionFourierConductor

/-! # Numerical depth from the principal congruence filtration of Dˣ

The valuation on D extending the one on the field is half the
valuation of the reduced norm. For the group at depth r+ we need
only test nonidentity elements, for which this valuation is finite.
-/
namespace ACSP.OddDivision
open NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel
open WithZero ClassSet Weil
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] [StarRing D] [Algebra (v.adicCompletion F) D]
    (C : QuaternionModel (v.adicCompletion F) D) {k : Type} [Field k]
    {E : Type} [AddCommGroup E] [Module k E] {τ : Dˣ →* E ≃ₗ[k] E}
    {d : Dˣ} {n : ℕ}

def beyond (r : ℚ) (u : Dˣ) : Prop :=
  ∃ j : ℕ, Valued.v (C.nrd (u.val - 1)) = exp (-(j:ℤ)) ∧ 2 * r < (j:ℚ)

def depthSet (τ : Dˣ →* E ≃ₗ[k] E) : Set ℚ :=
  {r | 0 ≤ r ∧ ∃ x : E, x ≠ 0 ∧ ∀ u : Dˣ, beyond C r u → τ u x = x}

theorem beyond_conjugate {r : ℚ} {u : Dˣ} (hu : beyond C r u) (g : Dˣ) :
    beyond C r (g⁻¹*u*g) := by
  have eq : (g⁻¹*u*g).val - 1 = g.inv * (u.val-1) * g.val := by
    rw [Units.val_mul,Units.val_mul,mul_sub,sub_mul,mul_one,g.inv_val]
    rfl
  obtain ⟨j,e,lt⟩ := hu
  refine ⟨j,?_,lt⟩
  rw [eq,C.nrd_mul,C.nrd_mul,mul_right_comm,← C.nrd_mul,g.inv_val,
    show C.nrd 1 = 1 by simp [nrd],one_mul,e]

theorem trivial_beyond (ir : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤)
    {r : ℚ} (hr : r ∈ depthSet C τ) {u : Dˣ} (hu : beyond C r u) : τ u = 1 := by
  let W : Submodule k E := {
    carrier := {x | ∀ a : Dˣ, beyond C r a → τ a x = x}
    zero_mem' := fun _ _ => map_zero _
    add_mem' := fun {x y} hx hy a ha => by rw [map_add,hx a ha,hy a ha]
    smul_mem' := fun c x hx a ha => by rw [map_smul,hx a ha] }
  have st : Stable τ W := by
    intro g x hx a ha
    change τ a (τ g x) = τ g x
    rw [← LinearEquiv.mul_apply,← map_mul,show a*g = g*(g⁻¹*a*g) by group,map_mul,
      LinearEquiv.mul_apply,hx _ (beyond_conjugate C ha g)]
  obtain ⟨x,nx,fx⟩ := hr.2
  have full := ir W st ((Submodule.ne_bot_iff _).mpr ⟨x,fx,nx⟩)
  apply LinearEquiv.ext
  intro y
  have hy : y ∈ W := by rw [full]; trivial
  exact hy u hu

theorem last_depth (norm : ∀ x, ‖x‖ = C.absolute x)
    (ir : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤) (last : LastUnit τ d)
    (level : Valued.v (C.nrd (d.val-1)) = exp (-(n:ℤ))) :
    IsLeast (depthSet C τ) ((n:ℚ) / 2) := by
  constructor
  · have : Nontrivial E := by
      by_contra! h
      exact last.moves (Subsingleton.elim _ _)
    obtain ⟨x,nx⟩ := exists_ne (0:E)
    refine ⟨by positivity,x,nx,?_⟩
    rintro u ⟨j,hj,gt⟩
    have lt : n < j := by exact_mod_cast (show (n:ℚ) < j by linarith)
    have close : ‖u.val-1‖ < ‖d.val-1‖ := by
      rw [← reduced_lt C norm,hj,level,exp_lt_exp]
      omega
    rw [last.closer u close]
    rfl
  · intro r hr
    by_contra! h
    exact last.moves (trivial_beyond C ir hr ⟨n,level,by linarith⟩)

end
end ACSP.OddDivision
