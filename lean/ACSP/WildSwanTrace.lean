import ACSP.SwanAtOdd
import ACSP.WildTraces

/-! # Detecting positive Swan conductor by a trace on wild inertia

Only the restriction of the local parameter to wild inertia is needed.
Its action factors through the extension used to compute the lower groups.
-/
namespace ACSP.LocalInertia
open Matrix
attribute [local instance] closureNorm ultra
noncomputable section
variable {K k : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [Field k]
local notation "Ω" => AlgebraicClosure K
local notation "G" => Gal(AlgebraicClosure K/K)
variable (E : IntermediateField K (AlgebraicClosure K)) (π : AlgebraicClosure K)
    (φ : wild K →* GL (Fin 2) k)

def wildFixed (S : Set (G)) : Submodule k (Fin 2 → k) where
  carrier := {x | ∀ g : wild K, g.val ∈ S → (φ g).val *ᵥ x = x}
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy g hg => by rw [Matrix.mulVec_add,hx g hg,hy g hg]
  smul_mem' := fun c x hx g hg => by rw [Matrix.mulVec_smul,hx g hg]

def wildSum (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, restrictions E (lowerWild E π i) *
    (2 - Module.finrank k (wildFixed φ (lowerWild E π i)))

def WildSwan (s : ℕ) : Prop :=
  ∃ (E : IntermediateField K Ω) (π : Ω) (m : ℕ),
    FiniteDimensional K E ∧ IsGalois K E ∧
    π ∈ E ∧ 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ (∀ x ∈ E, ‖x‖ < 1 → ‖x‖ ≤ ‖π‖) ∧
    (∀ g : wild K, (∀ x ∈ E, g.val x = x) → φ g = 1) ∧
    (∀ g ∈ lowerWild E π m, ∀ x ∈ E, g x = x) ∧
    restrictions E (inertia K) * s = wildSum E π φ m

variable [FiniteDimensional K E] [IsGalois K E]

theorem restrictions_pos : 0 < restrictions E (inertia K) := by
  have f : ((fun g : G => fun x : E => g x.val) '' (inertia K : Set G)).Finite := by
    apply (Set.finite_range (fun h : Gal(E/K) => fun x : E => (h x).val)).subset
    rintro _ ⟨g,_,rfl⟩
    exact ⟨AlgEquiv.restrictNormalHom E g,funext fun x => g.restrictNormal_commutes E x⟩
  exact (Set.ncard_pos f).mpr ⟨_,1,(inertia K).one_mem,rfl⟩

theorem wild_torsion (fac : ∀ g : wild K, (∀ x ∈ E, g.val x = x) → φ g = 1)
    (g : wild K) : IsOfFinOrder (φ g) := by
  obtain ⟨m,hm,h⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (isOfFinOrder_of_finite (AlgEquiv.restrictNormalHom E g.val))
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,?_⟩
  rw [← _root_.map_pow]
  apply fac
  intro x hx
  have eq : AlgEquiv.restrictNormalHom E (g.val^m) = 1 := by rw [_root_.map_pow,h]
  have r := (g.val^m).restrictNormal_commutes E (⟨x,hx⟩ : E)
  exact r.symm.trans (congrArg (fun a : Gal(E/K) => (a ⟨x,hx⟩).val) eq)

theorem Swan.restrict_wild {τ : Gal(AlgebraicClosure K/K) →* GL (Fin 2) k}
    {s : ℕ} (h : Swan τ s) : WildSwan (τ.comp (wild K).subtype) s := by
  obtain ⟨M,z,m,fd,gal,hz,nz,lt,mx,kill,stop,_,eq⟩ := h
  refine ⟨M,z,m,fd,gal,hz,nz,lt,mx,fun g => kill _ g.property,stop,eq.trans ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  have e : fixedColumns τ (lowerWild M z i) =
      wildFixed (τ.comp (wild K).subtype) (lowerWild M z i) := by
    ext x
    exact ⟨fun a g hg => a g.val hg,fun a g hg => a ⟨g,hg.1⟩ hg⟩
  rw [e]

variable [CharZero k]

theorem wild_identity (fac : ∀ g : wild K, (∀ x ∈ E, g.val x = x) → φ g = 1)
    (g : wild K) (tr : (φ g).val.trace = 2) (sq : (φ (g^2)).val.trace = 2) : φ g = 1 := by
  rw [_root_.map_pow,Units.val_pow_eq_pow_val] at sq
  have det : (φ g).val.det = 1 := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : k) ≠ 0)
    rw [Hecke.Wild.twice_det,tr,sq]
    ring
  obtain ⟨m,pos,h⟩ := isOfFinOrder_iff_pow_eq_one.mp (wild_torsion E φ fac g)
  apply Units.ext
  exact Hecke.Wild.finite_unipotent _ tr det pos (by rw [← Units.val_pow_eq_pow_val,h,Units.val_one])

theorem WildSwan.trace_ne {s : ℕ} (sw : WildSwan φ s) (pos : 0 < s) :
    ∃ g : wild K, (φ g).val.trace ≠ 2 := by
  by_contra! all
  obtain ⟨E,π,m,fd,gal,_,_,_,_,fac,_,eq⟩ := sw
  have nz := Nat.mul_pos (restrictions_pos E) pos
  rw [eq] at nz
  apply nz.ne'
  apply Finset.sum_eq_zero
  intro i _
  have full : wildFixed φ (lowerWild E π i) = ⊤ := by
    apply top_unique
    intro x _ g _
    rw [wild_identity E φ fac g (all g) (all (g^2)),Units.val_one,one_mulVec]
  rw [full,finrank_top,Module.finrank_pi,Fintype.card_fin,tsub_self,mul_zero]

end
end ACSP.LocalInertia
