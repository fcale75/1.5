import ACSP.CompactClasses
import ACSP.PerpendicularOrbit
import ACSP.BallRelations
import ACSP.WeilCore

/-!
# A simple space of nonconstant functions

Minimize dimension among finite stable spaces containing some
nonconstant function. One commuting difference operator detects
that function and kills every constant. Its restriction is injective
by minimality. Any nonzero stable subspace therefore also contains
a nonconstant function and is equal to the whole space.
-/
namespace ACSP.Balls
open Weil Module
noncomputable section
variable {T K k : Type} [Group K] [Field k]
    {σ : K →* (T → k) ≃ₗ[k] (T → k)} {U : Submodule k (T → k)}

structure SimpleSpace (σ : K →* (T → k) ≃ₗ[k] (T → k)) (W : Submodule k (T → k)) : Prop where
  finite : FiniteDimensional k W
  stable : Stable σ W
  ne : W ≠ ⊥
  varies : ∀ f ∈ W, f ≠ 0 → Varies f
  simple : ∀ L ≤ W, Stable σ L → L ≠ ⊥ → L = W

theorem minimal_functions (stable : Stable σ U) {b : T → k} (mem : b ∈ U)
    (var : Varies b) (fin : (Set.range (fun g => σ g b)).Finite)
    (move : ∀ f ∈ U, Varies f → ∃ d : (T → k) →ₗ[k] (T → k),
      Varies (d f) ∧ (∀ y ∈ U, d y ∈ U) ∧
      (∀ g y, σ g (d y) = d (σ g y)) ∧ (∀ y, ¬Varies y → d y = 0)) :
    ∃ W ≤ U, SimpleSpace σ W := by
  classical
  let P := fun n : ℕ => ∃ W ≤ U, FiniteDimensional k W ∧ Stable σ W ∧
    (∃ f ∈ W, Varies f) ∧ finrank k W = n
  have start : ∃ n, P n := by
    refine ⟨_,orbit σ b,Submodule.span_le.mpr ?_,
      FiniteDimensional.span_of_finite k fin,?_,⟨b,?_,var⟩,rfl⟩
    · rintro _ ⟨g,rfl⟩
      exact stable g b mem
    · intro g
      change orbit σ b ≤ (orbit σ b).comap (σ g).toLinearMap
      apply Submodule.span_le.mpr
      rintro _ ⟨h,rfl⟩
      exact Submodule.subset_span ⟨g*h,by change σ (g*h) b = σ g (σ h b); rw [map_mul,LinearEquiv.mul_apply]⟩
    · exact Submodule.subset_span ⟨1,by simp⟩
  obtain ⟨W,sub,fd,st,⟨f,hf,vf⟩,size⟩ := Nat.find_spec start
  have low {L : Submodule k (T → k)} (le : L ≤ U) (fl : FiniteDimensional k L)
      (sl : Stable σ L) (ex : ∃ y ∈ L, Varies y) : finrank k W ≤ finrank k L :=
    size.trans_le (Nat.find_min' start ⟨L,le,fl,sl,ex,rfl⟩)
  obtain ⟨d,vd,du,eq,kill⟩ := move f (sub hf) vf
  let D := d.comp W.subtype
  have incl : D.range ≤ U := by
    rintro _ ⟨y,rfl⟩
    exact du _ (sub y.property)
  have sd : Stable σ D.range := by
    rintro g _ ⟨y,rfl⟩
    exact ⟨⟨_,st g _ y.property⟩,(eq g y.val).symm⟩
  have le := low incl (by infer_instance) sd ⟨_,⟨⟨f,hf⟩,rfl⟩,vd⟩
  have inj : Function.Injective D := by
    have h := D.finrank_range_add_finrank_ker
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  have varies : ∀ y ∈ W, y ≠ 0 → Varies y := by
    intro y hy ne
    by_contra hv
    exact ne (congrArg Subtype.val (inj ((show D ⟨y,hy⟩ = 0 from kill y hv).trans
      (map_zero D).symm)))
  refine ⟨W,sub,fd,st,?_,varies,?_⟩
  · intro e
    obtain ⟨x,y,ne⟩ := vf
    rw [e,Submodule.mem_bot] at hf
    exact ne (by rw [hf]; rfl)
  · intro L l sl nl
    obtain ⟨y,hy,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nl
    exact Submodule.eq_of_le_of_finrank_le l (low (l.trans sub)
      (Submodule.finiteDimensional_of_le l) sl ⟨y,hy,varies y (l hy) ne⟩)

end
end ACSP.Balls
