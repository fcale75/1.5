import ACSP.DepthWeilFormula
import ACSP.DepthExact
import ACSP.WeilBall

/-! # Fixed spaces in the image of one plus reflection -/
namespace ACSP.Sp.Parameter.Depth
open Matrix Weil
open scoped Matrix
noncomputable section
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {c s : Pˣ} {t : P}
variable [CharZero P] [ProperSpace P] {k : Type} [Field k] [CharP k 2]
    {ψ : P → kˣ} (A : Base O ψ) (i : I)
local notation "W" => Test k I P
local notation "ω" => A.action i c
open Filter Topology Module

variable [NeBot (𝓝[≠] (0 : I → P))]

def rangeFixed (c : Pˣ) (t : P) :
    fixedSpace O t (fullModel A i c).coreAction ≃ₗ[k]
      ↥((fullModel A i c).difference.range ⊓ fixedSpace O t (A.action i c) :
        Submodule k (Test k I P)) := by
  let M := fullModel A i c
  let l := M.embed.comp (fixedSpace O t M.coreAction).subtype
  have eq : l.range = M.difference.range ⊓ fixedSpace O t (A.action i c) := by
    ext f
    constructor
    · rintro ⟨x,rfl⟩
      refine ⟨(M.identify.symm x.val).property,fun g p => ?_⟩
      exact (M.embed_equivariant g x.val).symm.trans (congrArg M.embed (x.property g p))
    rintro ⟨mem,fix⟩
    let x := M.identify ⟨f,mem⟩
    have same : M.embed x = f := by
      change (M.identify.symm (M.identify ⟨f,mem⟩)).val = f
      rw [M.identify.symm_apply_apply]
    refine ⟨⟨x,fun g p => M.embed_injective ?_⟩,same⟩
    rw [M.embed_equivariant,same]
    exact fix g p
  exact (LinearEquiv.ofInjective l (M.embed_injective.comp Subtype.val_injective)).trans
    (LinearEquiv.ofEq _ _ eq)

end
end ACSP.Sp.Parameter.Depth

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

include p in
theorem image_formula {d : ℤ} (a : Valued.v c.val = WithZero.exp (-d))
    {j : ℕ} (pos : 0 < j) :
    finrank k ((fullModel A i c).difference.range ⊓
      fixedSpace (R).toSubring (π.val^j) (A.action i c) : Submodule k (Test k I K)) =
      ((Ideal.absNorm v.asIdeal ^ Fintype.card I) ^ width j d - 1) / 2 := by
  let _ : NeBot (𝓝[≠] (0 : I → K)) := Arithmetic.OddProduct.punctured i
  exact (rangeFixed A i c (π.val^j)).finrank_eq.symm.trans (local_formula v A i p a pos).2

end
end ACSP.Sp.Parameter.Depth
