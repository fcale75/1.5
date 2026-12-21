import ACSP.FullSplitFactors
import ACSP.StrongAway

/-!
# Clearing the unprescribed denominators

Weak approximation handles the finite exceptional set at the same
time as the prescribed places. Correct the finitely many remaining
nonintegral components inside the given subgroup, one at a time.
-/
namespace ACSP.LocalGroups
open Detection NumberField IsDedekindDomain Matrix Sp.Line ClassSet FiniteIdeles
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F] {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {N : Norms (F := F) L}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

open Filter Topology Arithmetic

namespace Norms
variable {H Γ : Subgroup N.ν.ker}

/-- Approximation in finitely many local norm-one groups. -/
def Weak (N : Norms (F := F) L) (Γ : Subgroup N.ν.ker) : Prop :=
  ∀ s : Set Pl, s.Finite → ∀ y : ∀ v, L.G v, (∀ v ∈ s, y v ∈ (N.n v).ker) →
    ∀ U : ∀ v, Set (L.G v), (∀ v ∈ s, U v ∈ 𝓝 (y v)) →
      ∃ g ∈ Γ, ∀ v ∈ s, (g : L.H) v ∈ U v

theorem correct (g : N.ν.ker) (hg : g ∈ H) (D : Set Pl) (fin : D.Finite)
    (full : ∀ v ∈ D, ∀ x, (N.part v).incl x ∈ H) :
    ∃ h ∈ H, (∀ v ∈ D, h.val v = 1) ∧ ∀ v ∉ D, h.val v = g.val v := by
  induction D, fin using Set.Finite.induction_on with
  | empty => exact ⟨g,hg,by simp,fun _ _ => rfl⟩
  | @insert v D out _ ih =>
    obtain ⟨y,hy,one,eq⟩ := ih (fun w hw => full w (Set.mem_insert_of_mem _ hw))
    let h := y * ((N.part v).incl (N.coordinate v y))⁻¹
    have fixed (w : Pl) (ne : w ≠ v) : h.val w = y.val w := by
      change (N.coordinate w h).val = (N.coordinate w y).val
      unfold h
      rw [map_mul,map_inv,N.part_disjoint _ ne,inv_one,mul_one]
    refine ⟨h,H.mul_mem hy (H.inv_mem (full v (Set.mem_insert _ _) _)),?_,?_⟩
    · rintro w (rfl|hw)
      · change (N.coordinate w h).val = 1
        change ((N.part w).proj (y * ((N.part w).incl ((N.part w).proj y))⁻¹)).val = 1
        rw [map_mul,map_inv,(N.part w).left,mul_inv_cancel]
        rfl
      rw [fixed w (fun e => out (e ▸ hw)),one w hw]
    intro w hw
    rw [Set.mem_insert_iff,not_or] at hw
    exact (fixed w hw.1).trans (eq w hw.2)

theorem Weak.strong (weak : N.Weak Γ) (sub : Γ ≤ H)
    (full : ∀ᶠ v in cofinite, ∀ x, (N.part v).incl x ∈ H) :
    StrongApproximation N.ν.ker.subtype H (fun v => (N.n v).ker) := by
  classical
  intro s fin y hy U near
  let B := {v | ¬ ∀ x, (N.part v).incl x ∈ H}
  have fb : B.Finite := eventually_cofinite.mp full
  let f := fun v => if v ∈ s then y v else 1
  let W := fun v => if v ∈ s then U v else (L.K v : Set (L.G v))
  have atN (v) (_ : v ∈ s ∪ B) : f v ∈ (N.n v).ker := by
    by_cases e : v ∈ s
    · simpa [f,e] using hy v e
    simp [f,e]
  have atW (v) (_ : v ∈ s ∪ B) : W v ∈ 𝓝 (f v) := by
    by_cases e : v ∈ s
    · simpa [W,f,e] using near v e
    simpa [W,f,e] using (L.K v).isOpen.mem_nhds (L.K v).one_mem
  obtain ⟨g,hg,hit⟩ := weak _ (fin.union fb) f atN W atW
  let D := {v | g.val v ∉ L.K v} \ (s ∪ B)
  have fd : D.Finite := (eventually_cofinite.mp g.val.eventually).sdiff
  obtain ⟨h,hh,one,eq⟩ := correct g (sub hg) D fd (fun _ hv =>
    not_not.mp fun bad => hv.2 (Or.inr bad))
  refine ⟨h,hh,?_,?_⟩
  · intro v hv
    change h.val v ∈ U v
    rw [eq v (fun m => m.2 (Or.inl hv))]
    simpa [W,hv] using hit v (.inl hv)
  intro v hv
  change h.val v ∈ L.K v
  by_cases e : v ∈ D
  · rw [one v e]
    exact (L.K v).one_mem
  rw [eq v e]
  by_cases b : v ∈ B
  · simpa [W,hv] using hit v (.inr b)
  exact by_contra fun m => e ⟨m,fun t => t.elim hv b⟩

end Norms
end
end ACSP.LocalGroups
