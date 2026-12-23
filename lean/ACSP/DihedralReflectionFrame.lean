import ACSP.DihedralLineSignature

/-! # The reflections from a rational vector with nonpositive orthogonal projection -/
namespace ACSP.Hermitian.Form
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module D V]
    (H : Form D V)
open QuaternionModel Module
variable [Algebra ℚ D] (B : QuaternionModel ℚ D)
    (L₀ L₁ : Submodule D V)
local notation "ι" => algebraMap ℚ D

def ProjectionWitness : Prop :=
  ∃ x ∈ L₀, ∃ y ∈ L₁, x ≠ y ∧ H.h (x-y) y = 0 ∧
    ∃ t d : ℚ, H.h x x = ι t ∧ 0 < t ∧ H.h (x-y) (x-y) = ι d ∧ d ≤ 0

theorem projected_vectors (sur : B.NormTheorem) (w : H.ProjectionWitness L₀ L₁) :
    ∃ P : H.addedLine.UnitPair, P.first.1 ∈ L₀ ∧ P.first.2 = 0 ∧ P.second.1 ∈ L₁ := by
  obtain ⟨x,hx,y,hy,ne,orth,t,d,xx,pos,diff,le⟩ := w
  have split : H.h (x-y) (x-y) + H.h y y = H.h x x := by
    have e := H.add (x-y) y (x-y+y)
    rw [H.add_right (x-y),H.add_right y,H.symm (x-y) y,orth,star_zero,
      add_zero,zero_add] at e
    rw [sub_add_cancel] at e
    exact e.symm
  have yy : H.h y y = ι (t-d) := by
    rw [map_sub,← xx,← diff,← split,add_sub_cancel_left]
  exact H.two_vectors B sur L₀ L₁ hx hy ne pos (by linarith : t ≤ t-d) xx yy orth

variable [CharZero D] [FiniteDimensional D V] {σ : ℚ →+* ℝ} {u : V} {a : ℚ}

theorem reflection_frame (defi : B.definite) (sur : B.NormTheorem)
    (sig : Signature H σ u a) (w : H.ProjectionWitness L₀ L₁)
    {m : ℕ} (dim : 2 + m = finrank D V) :
    ∃ P : H.addedLine.UnitPair, Nonempty (P.Frame m) ∧
      (∀ g : H.group, (∀ x ∈ L₀, g.val x = x) → Commute (H.addIdentity g) P.s₀) ∧
      (∀ g : H.group, (∀ x ∈ L₁, g.val x = x) → Commute (H.addIdentity g) P.s₁) := by
  obtain ⟨P,p,_,q⟩ := H.projected_vectors B L₀ L₁ sur w
  have d : 3 + m = finrank D (V × D) := by rw [finrank_prod,finrank_self]; omega
  exact ⟨P,UnitPair.frame_exists B sur (added_signature B defi sig) P d,
    fun g h => P.first_commutes _ (Prod.ext (h _ p) rfl),
    fun g h => P.second_commutes _ (Prod.ext (h _ q) rfl)⟩

end
end ACSP.Hermitian.Form
