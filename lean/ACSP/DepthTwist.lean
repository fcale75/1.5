import ACSP.DepthScaling

/-! # The same subquotient contributes with the shifted parameter after twisting -/
namespace ACSP.Sp.Parameter.Depth
open NumberField IsDedekindDomain HeightOneSpectrum IsLocalRing
open Filter Topology Module
noncomputable section
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "R" => v.adicCompletionIntegers F
variable {I : Type} [Fintype I] [DecidableEq I] {k : Type} [Field k] [CharP k 2]
    {ψ : v.adicCompletion F → kˣ} (A : Base (v.adicCompletionIntegers F).toSubring ψ)
    (i : I) {c π : (v.adicCompletion F)ˣ}
    (p : Valued.v π.val = WithZero.exp (-1 : ℤ))
open Weil
variable {V : Type} [AddCommGroup V] [Module k V]
    (ρ : GroupSp I (v.adicCompletion F) →* V ≃ₗ[k] V)
    (U : Submodule k V)
local notation "Q₀" => Ideal.absNorm v.asIdeal ^ Fintype.card I
variable (avg : Average (v.adicCompletionIntegers F).toSubring π ρ)
    (fin : ∀ j : ℕ, 0 < j →
      FiniteDimensional k (fixedSpace (v.adicCompletionIntegers F).toSubring (π.val^j) ρ))
    (vis : Visible v A i ρ)
variable {s : (v.adicCompletion F)ˣ} {t : ℤ} (val : Valued.v s.val = WithZero.exp (-t))
    (odd : t % 2 = 1)
local notation "σ" => MonoidHom.comp ρ (MulEquiv.toMonoidHom (change s))
variable (av : Average (v.adicCompletionIntegers F).toSubring π (ρ.comp (change s).toMonoidHom))
    (fi : ∀ j : ℕ, 0 < j → FiniteDimensional k
      (fixedSpace (v.adicCompletionIntegers F).toSubring (π.val^j) (ρ.comp (change s).toMonoidHom)))
include p avg fin vis val av fi in
set_option maxHeartbeats 2400000 in
theorem remove_pair (st : Stable ρ U) {x : V} (hx : x ∈ U)
    (move : ¬ ∀ g, ρ g x = x) :
    ∃ L : Submodule k V, Stable ρ L ∧
      ((∀ j : ℕ, 0 < j → heights v ρ U π j = 1 + heights v ρ L π j ∧
        heights v (σ) U π j = 1 + heights v (σ) L π j) ∨
        ∃ d : ℤ, ∀ j : ℕ, 0 < j →
          heights v ρ U π j = weight (Q₀) j d + heights v ρ L π j ∧
          heights v (σ) U π j = weight (Q₀) j (d+t) + heights v (σ) L π j) := by
  have st' : Stable (σ) U := fun g => st (change s g)
  have : Group.IsPerfect (GroupSp I K) := Sp.perfect
  have : NeBot (𝓝[≠] (0 : I → K)) := Arithmetic.OddProduct.punctured i
  obtain ⟨z,T,eq,nz⟩ := vis x move
  let M := fullModel A i z
  have ev : A.action i z M.J (A.ball I) = A.ball I := by
    apply Subtype.ext
    funext y
    exact (M.reflect _ y).trans ((A.indicator I).reflect y)
  have res : Respects ρ (A.action i z) U T := fun g y _ => eq g y
  have n : U.map T ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨_,⟨x,hx,rfl⟩,nz⟩
  rcases select_quotient M st res n (A.ball I) ev (A.indicator I).one with
    ⟨l,r,im⟩ | ⟨l,r,im⟩
  · let d := -(Valued.v z.val).log
    have a : Valued.v z.val = WithZero.exp (-d) := by
      rw [show -d = (Valued.v z.val).log by simp [d],WithZero.exp_log (by simp)]
    refine ⟨_,Respects.kernel st r,Or.inr ⟨d,fun j pos => ?_⟩⟩
    have e := Respects.count st r avg pos (fin j pos)
    rw [im,image_formula v A i p a pos] at e
    have b : Valued.v (z*s).val = WithZero.exp (-(d+t)) := by
      rw [Units.val_mul,map_mul,a,val,← WithZero.exp_add,neg_add]
    have r' : Respects (σ) (A.action i (z*s)) U l := by
      intro g y hy
      rw [← scale_action]
      exact r (change s g) y hy
    have e' := Respects.count st' r' av pos (fi j pos)
    rw [im,difference_eq A i z (z*s),image_formula v A i p b pos] at e'
    exact ⟨e,e'⟩
  refine ⟨_,Respects.kernel st r,Or.inl (fun j pos => ?_)⟩
  have r' : Respects (σ) 1 U l := fun g y hy => r (change s g) y hy
  have e := Respects.count st r avg pos (fin j pos)
  have e' := Respects.count st' r' av pos (fi j pos)
  have top : fixedSpace (R).toSubring (π.val^j) (1 : GroupSp I K →* k ≃ₗ[k] k) = ⊤ :=
    top_unique fun _ _ _ _ => rfl
  rw [im,top,inf_idem,finrank_top,finrank_self] at e e'
  exact ⟨e,e'⟩

end
end ACSP.Sp.Parameter.Depth
