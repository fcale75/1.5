import ACSP.DepthCoordinates

/-! # Dimension of the principal invariants of the Weil constituent -/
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
variable {Y : Type} [AddCommGroup Y] (R : Reps I O c s Y)

open Module Filter Topology

include R in
theorem dimension [Fintype Y] (h : Bounds O c s t) :
    FiniteDimensional k (vectors A i c t) ∧
      finrank k (vectors A i c t) = (Fintype.card Y - 1) / 2 := by
  classical
  let e : Y ↪ ℕ := ⟨fun y => ((Fintype.equivFin Y) y).val,
    Fin.val_injective.comp (Fintype.equivFin Y).injective⟩
  let l := LinearEquiv.ofBijective (samples A i R e t)
    ⟨injective_samples A i R e h,surjective_samples A i R e h⟩
  refine ⟨Module.Finite.of_injective l.toLinearMap l.injective,?_⟩
  rw [l.finrank_eq,finrank_pi,← Nat.card_eq_fintype_card,
    half_count e (R.free A)]

def fixedSpace {V : Type} [AddCommGroup V] [Module k V] (O : Subring P) (t : P)
    (ρ : GroupSp I P →* V ≃ₗ[k] V) : Submodule k V where
  carrier := {f | ∀ g, Principal O t g → ρ g f = f}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun a b g p => by rw [map_add,a g p,b g p]
  smul_mem' := fun _ _ a g p => by rw [map_smul,a g p]

def fullModel (c : Pˣ) : Model P (I → P) (A.action i c) :=
  (A.covariance i c).model (A.nt (mul_ne_zero two_ne_zero c.ne_zero)) i
    (A.indicator I).one (A.indicator I).reflect

variable [NeBot (𝓝[≠] (0 : I → P))]

def coreFixed (c : Pˣ) (t : P) :
    fixedSpace O t (fullModel A i c).coreAction ≃ₗ[k] vectors A i c t := by
  let M := fullModel A i c
  have val (x : Axis.Core k (I → P)) : (M.embed x).val = x.val := M.embed_val x
  let l := M.embed.comp (fixedSpace O t M.coreAction).subtype
  have eq : l.range = vectors A i c t := by
    ext f
    constructor
    · rintro ⟨x,rfl⟩
      have e : (l x).val = x.val.val := val x.val
      refine ⟨fun g p => ?_,fun y => by rw [e,x.val.property.2.2.1],by
        rw [e,x.val.property.2.2.2 rfl]⟩
      exact (M.embed_equivariant g x.val).symm.trans (congrArg M.embed (x.property g p))
    rintro ⟨fix,even,zero⟩
    let x : Axis.Core k (I → P) :=
      ⟨f.val,f.property.1,f.property.2,even,fun _ => zero⟩
    have same : M.embed x = f := Subtype.ext (val x)
    refine ⟨⟨x,fun g p => M.embed_injective ?_⟩,same⟩
    rw [M.embed_equivariant,same]
    exact fix g p
  exact (LinearEquiv.ofInjective l (M.embed_injective.comp Subtype.val_injective)).trans
    (LinearEquiv.ofEq _ _ eq)

include R in
theorem core_dimension [Fintype Y] (h : Bounds O c s t) :
    FiniteDimensional k (fixedSpace O t (fullModel A i c).coreAction) ∧
      finrank k (fixedSpace O t (fullModel A i c).coreAction) = (Fintype.card Y - 1) / 2 := by
  obtain ⟨fin,dim⟩ := dimension A i R h
  let E := coreFixed A i c t
  exact ⟨Module.Finite.of_surjective E.symm.toLinearMap E.symm.surjective,E.finrank_eq.trans dim⟩

end
end ACSP.Sp.Parameter.Depth
