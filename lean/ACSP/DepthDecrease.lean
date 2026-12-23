import ACSP.DepthSimpleQuotient
import ACSP.DepthCoreImage
import ACSP.DepthCounts

/-! # Removing one quotient at all depths simultaneously -/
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

def Visible (A : Base (R).toSubring ψ) (i : I) (ρ : GroupSp I K →* V ≃ₗ[k] V) : Prop :=
  ∀ x : V, (¬ ∀ g, ρ g x = x) →
    ∃ (z : (K)ˣ) (T : V →ₗ[k] Test k I K),
      (∀ g y, T (ρ g y) = A.action i z g (T y)) ∧ T x ≠ 0

def heights (π : (K)ˣ) (j : ℕ) :=
  finrank k (U ⊓ fixedSpace (R).toSubring (π.val^j) ρ : Submodule k V)

variable (avg : Average (v.adicCompletionIntegers F).toSubring π ρ)
    (fin : ∀ j : ℕ, 0 < j →
      FiniteDimensional k (fixedSpace (v.adicCompletionIntegers F).toSubring (π.val^j) ρ))
    (vis : Visible v A i ρ)

include p avg fin vis in
set_option maxHeartbeats 2000000 in
theorem remove_one (st : Stable ρ U) {x : V} (hx : x ∈ U)
    (move : ¬ ∀ g, ρ g x = x) :
    ∃ L : Submodule k V, Stable ρ L ∧
      ((∀ j : ℕ, 0 < j → heights v ρ U π j = 1 + heights v ρ L π j) ∨
        ∃ d : ℤ, ∀ j : ℕ, 0 < j →
          heights v ρ U π j = weight (Q₀) j d + heights v ρ L π j) := by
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
    exact e
  refine ⟨_,Respects.kernel st r,Or.inl (fun j pos => ?_)⟩
  have e := Respects.count st r avg pos (fin j pos)
  have top : fixedSpace (R).toSubring (π.val^j) (1 : GroupSp I K →* k ≃ₗ[k] k) = ⊤ :=
    top_unique fun _ _ _ _ => rfl
  rw [im,top,inf_idem,finrank_top,finrank_self] at e
  exact e

end
end ACSP.Sp.Parameter.Depth
