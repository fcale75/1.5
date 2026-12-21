import ACSP.CentralExtension
import ACSP.UnboundedLines

/-!
# The principal actions after adjoining the center

At each prescribed place the next principal subgroup lies in
the compact level. The preceding one normalizes it. The inclusion
of all scalars is automatic after enlarging the level.
-/
namespace ACSP.Balls
open ClassSet Sp.Line Matrix Picard
open scoped Matrix
noncomputable section

variable {T A k N : Type} [Group A] [Group T] [Field k] [CommGroup N]
    [TopologicalSpace T] {Δ : Subgroup T} {V : Subgroup A} {e : T →* A}
    {s : N →* A} {v : OddPlace T k Δ} {m : ℕ} {inc : GL (Fin 2) v.P →* A}

structure PrincipalAt (e : T →* A) (s : N →* A) (V : Subgroup A)
    (v : OddPlace T k Δ) (m : ℕ) (inc : GL (Fin 2) v.P →* A) : Prop where
  onSL : ∀ (h : GL (Fin 2) v.P) (g : SL v.P), h.val = g.val → inc h = e (v.i g)
  norm : ∀ h : GL (Fin 2) v.P, ∀ X, h.val = entry (v.depth m) X →
    inc h ∈ Subgroup.normalizer (V : Set A)
  next : ∀ h : GL (Fin 2) v.P, ∀ Y, h.val = entry (v.depth m * (⟨_,v.int⟩ : v.O)) Y → inc h ∈ V
  scalar : ∀ h : GL (Fin 2) v.P, ∀ a : v.P, h.val = a • (1 : Matrix (Fin 2) (Fin 2) v.P) →
    inc h ∈ s.range

theorem PrincipalAt.layer (H : PrincipalAt e s V v m inc) (central : s.range ≤ Subgroup.center A)
    (units : ∀ x, v.red x ≠ 0 → IsUnit x) (zero : v.red ⟨_,v.int⟩ = 0) (odd : (2:v.F) ≠ 0) :
    Nonempty (AtLevel e (withScalars s V) v m inc) := by
  let _ := Subgroup.normal_of_le_center central
  have norm (h : GL (Fin 2) v.P) (X) (eq : h.val = entry (v.depth m) X) :
      inc h ∈ Subgroup.normalizer (withScalars s V : Set A) := by
    have n : inc h ∈ Subgroup.normalizer (s.range : Set A) := by
      rw [Subgroup.normalizer_eq_top]
      exact Subgroup.mem_top _
    rw [Subgroup.mem_normalizer_iff_map_conj_eq,withScalars,Subgroup.map_sup,
      Subgroup.mem_normalizer_iff_map_conj_eq.mp n,
      Subgroup.mem_normalizer_iff_map_conj_eq.mp (H.norm h X eq)]
  obtain ⟨p,hp⟩ := v.matrices m units zero odd inc H.onSL norm
    (fun h Y eq => (show V ≤ withScalars s V from le_sup_right) (H.next h Y eq))
    (fun h a eq => (show s.range ≤ withScalars s V from le_sup_left) (H.scalar h a eq))
  exact ⟨⟨p,hp⟩⟩

end
end ACSP.Balls
