import ACSP.FiniteSteps
import ACSP.StrongApproximation

/-!
# Reducing strong approximation to one factor at a time

Weak approximation suffices at the exceptional primes. At each other
prime we need only prove that the closure contains that local factor.
-/
namespace ACSP.Arithmetic
open Topology Filter
noncomputable section
variable {ι R : Type} [Group R] {M : LocalGroups ι} {Γ : Subgroup M.H}

theorem clear_finite (g : M.H) (hg : g ∈ Γ) (D : Set ι) (fin : D.Finite)
    (full : ∀ v ∈ D, (M.factor v).incl.range ≤ Γ) :
    ∃ h ∈ Γ, (∀ v ∈ D, h v = 1) ∧ ∀ v ∉ D, h v = g v := by
  induction D, fin using Set.Finite.induction_on with
  | empty => exact ⟨g,hg,by simp,fun _ _ => rfl⟩
  | @insert v D out _ ih =>
    obtain ⟨y,hy,one,eq⟩ := ih (fun w hw => full w (Set.mem_insert_of_mem _ hw))
    let h := y * ((M.factor v).incl (y v))⁻¹
    have fixed (w : ι) (ne : w ≠ v) : h w = y w := by
      change (M.factor w).proj (y * ((M.factor v).incl (y v))⁻¹) = y w
      rw [map_mul,map_inv,M.disjoint ne,inv_one,mul_one]
      rfl
    refine ⟨h,Γ.mul_mem hy (Γ.inv_mem (full v (Set.mem_insert _ _) ⟨_,rfl⟩)),?_,?_⟩
    · rintro w (rfl|hw)
      · change (M.factor w).proj (y * ((M.factor w).incl ((M.factor w).proj y))⁻¹) = 1
        rw [map_mul,map_inv,(M.factor w).left,mul_inv_cancel]
      rw [fixed w (fun e => out (e ▸ hw)),one w hw]
    intro w hw
    rw [Set.mem_insert_iff,not_or] at hw
    exact (fixed w hw.1).trans (eq w hw.2)

theorem strong_of_cofinite {ρ : R →* M.H}
    (weak : ∀ s : Set ι, s.Finite → DenseRange (fun g => fun i : s => ρ g i.val))
    (full : ∀ᶠ v in cofinite, (M.factor v).incl.range ≤ adelic ρ ⊤) :
    StrongApproximation ρ ⊤ (fun _ => ⊤) := by
  classical
  let Δ := adelic ρ ⊤
  let B := {v | ¬(M.factor v).incl.range ≤ Δ}
  have fb : B.Finite := eventually_cofinite.mp full
  have h : StrongApproximation (MonoidHom.id M.H) Δ (fun _ => ⊤) := by
    intro s fin y _ U near
    let f (i : (s ∪ B : Set ι)) := if i.val ∈ s then y i.val else 1
    let W (i : (s ∪ B : Set ι)) := if i.val ∈ s then U i.val else (M.K i.val : Set _)
    have n (i : (s ∪ B : Set ι)) : W i ∈ 𝓝 (f i) := by
      by_cases e : i.val ∈ s
      · simpa [W,f,e] using near _ e
      simpa [W,f,e] using (M.K i.val).isOpen.mem_nhds (M.K i.val).one_mem
    let : Finite (s ∪ B : Set ι) := (fin.union fb).to_subtype
    obtain ⟨_,hit,g,rfl⟩ := mem_closure_iff_nhds.mp (weak _ (fin.union fb) f) _
      (set_pi_mem_nhds (Set.toFinite Set.univ) (fun i _ => n i))
    let D := {v | ρ g v ∉ M.K v} \ (s ∪ B)
    have fd : D.Finite := (eventually_cofinite.mp (ρ g).eventually).sdiff
    obtain ⟨z,hz,one,eq⟩ := clear_finite (ρ g)
      (show ρ g ∈ Δ from (Subgroup.map ρ ⊤).le_topologicalClosure ⟨g,trivial,rfl⟩)
      D fd (fun _ hv => not_not.mp fun bad => hv.2 (Or.inr bad))
    refine ⟨z,hz,?_,?_⟩
    · intro v hv
      change z v ∈ U v
      rw [eq v (fun m => m.2 (Or.inl hv))]
      simpa [W,hv] using hit ⟨v,.inl hv⟩ (Set.mem_univ _)
    intro v hv
    change z v ∈ M.K v
    by_cases e : v ∈ D
    · rw [one v e]
      exact (M.K v).one_mem
    rw [eq v e]
    by_cases b : v ∈ B
    · simpa [W,hv] using hit ⟨v,.inr b⟩ (Set.mem_univ _)
    exact by_contra fun m => e ⟨m,fun t => t.elim hv b⟩
  apply strongApproximation_iff.mpr
  intro y hy
  have mem := h.closure y hy
  rw [adelic,Subgroup.map_id] at mem
  exact Δ.topologicalClosure_minimal le_rfl (Subgroup.isClosed_topologicalClosure _) mem

end
end ACSP.Arithmetic

namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open scoped NumberField.AdeleRing Quaternion
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Fintype I] [DecidableEq I] {B : QuaternionModel F D} {d : I → Fˣ}
    {M : LocalGroups (HeightOneSpectrum (𝓞 F))}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
namespace IsometryFactors
variable (T : IsometryFactors B d M) (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "A" => B.completed v
local notation "σ" => algebraMap F (v.adicCompletion F)
local notation "C" => B.localModel (σ)
local notation "H" => completedForm B d v
local notation "H₀" => B.hermitian d
variable [CharZero D]

theorem strong_of_factors (std : T.standard)
    (full : ∀ᶠ w in cofinite, (M.factor w).incl.range ≤ adelic (T.diagonal std) ⊤) :
    StrongApproximation (T.diagonal std) ⊤ (fun _ => ⊤) := by
  refine strong_of_cofinite ?_ full
  intro s fin
  let : Finite s := fin.to_subtype
  cases isEmpty_or_nonempty s with
  | inl h =>
    exact Function.Surjective.denseRange (fun y => ⟨1,funext fun i => isEmptyElim i⟩)
  | inr h => exact T.weak_finite s

end IsometryFactors
end
end ACSP.Arithmetic
