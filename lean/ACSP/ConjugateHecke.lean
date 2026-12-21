import ACSP.HeckePlace

/-!
# A change of level by right translation

For V = a⁻¹Ua the map from U-classes to V-classes sends x to xa.
Conjugation also identifies the right cosets defining the two Hecke
sums, regardless of the chosen representatives.
-/
namespace ACSP.ClassSet
open DoubleCoset
noncomputable section
variable {A K : Type} [Group A] [Field K] {Γ U V : Subgroup A} {a : A}


def Transport (U V : Subgroup A) (a : A) := ∀ x, x ∈ U ↔ a⁻¹ * x * a ∈ V

namespace Transport
variable (h : Transport U V a)

include h in
theorem inv : Transport V U a⁻¹ := by
  intro x
  rw [inv_inv,h]
  simp [mul_assoc]

def shiftClasses {a : A} (Γ : Subgroup A) (c : Classes Γ U) : Classes Γ V := mk Γ V (c.out*a)

include h in
theorem shift_mk (Γ : Subgroup A) (x : A) : shiftClasses (V := V) (a := a) Γ (mk Γ U x) =
    mk Γ V (x*a) := by
  obtain ⟨γ,hγ,u,hu,e⟩ := mk_out_eq_mul Γ U x
  symm
  exact DoubleCoset.eq.mpr ⟨γ,hγ,_,(h u).mp hu,by rw [e]; simp [mul_assoc]⟩

def move (h : Transport U V a) (Γ : Subgroup A) (K : Type) [Field K] :
    (Classes Γ V → K) ≃ₗ[K] (Classes Γ U → K) where
  toFun f c := f (shiftClasses (a := a) Γ c)
  invFun f c := f (shiftClasses (a := a⁻¹) Γ c)
  left_inv f := by
    funext c
    rw [← out_eq' c]
    dsimp only
    rw [h.inv.shift_mk,h.shift_mk,inv_mul_cancel_right]
  right_inv f := by
    funext c
    rw [← out_eq' c]
    dsimp only
    rw [h.shift_mk,h.inv.shift_mk,mul_inv_cancel_right]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem move_mk (f : Classes Γ V → K) (x : A) :
    h.move Γ K f (mk Γ U x) = f (mk Γ V (x*a)) := congrArg f (h.shift_mk Γ x)

include h in
theorem carries {x y : A} (hy : y ∈ doubleCoset x U U) :
    a⁻¹*y*a ∈ doubleCoset (a⁻¹*x*a) V V := by
  obtain ⟨b,hb,c,hc,rfl⟩ := mem_doubleCoset.mp hy
  exact mem_doubleCoset.mpr ⟨_,(h b).mp hb,_,(h c).mp hc,by group⟩

variable [TopologicalSpace A] [IsTopologicalGroup A] (p : HeckePlace U) (q : HeckePlace V)
    (e : a⁻¹ * p.element * a = q.element)

include h e in
theorem match_rep (x : A) (hx : x ∈ p.S) :
    ∃! y, y ∈ q.S ∧ y⁻¹ * (a⁻¹*x*a) ∈ V :=
  q.unique _ (e ▸ h.carries (p.inside x hx))

include e in
theorem hecke_move (f : Classes Γ V → K) :
    hecke K Γ U p.S (h.move Γ K f) = h.move Γ K (hecke K Γ V q.S f) := by
  have e' : a⁻¹⁻¹ * q.element * a⁻¹ = p.element := by rw [← e,inv_inv]; group
  have rel (x y : A) : x⁻¹ * (a⁻¹⁻¹*y*a⁻¹) ∈ U ↔ y⁻¹ * (a⁻¹*x*a) ∈ V := by
    rw [h,inv_inv,← V.inv_mem_iff (x := y⁻¹ * (a⁻¹*x*a))]
    group
  have F := h.match_rep p q e
  have H := h.inv.match_rep q p e'
  choose i hi using fun x hx => (F x hx).exists
  choose j hj using fun y hy => (H y hy).exists
  funext c
  rw [← out_eq' c,hecke_apply p.representatives,h.move_mk,hecke_apply q.representatives]
  apply Finset.sum_bij' i j (fun x hx => (hi x hx).1) (fun y hy => (hj y hy).1)
  · intro x hx
    exact (H _ (hi x hx).1).unique (hj _ _) ⟨hx,(rel _ _).mpr (hi x hx).2⟩
  · intro y hy
    exact (F _ (hj y hy).1).unique (hi _ _) ⟨hy,(rel _ _).mp (hj y hy).2⟩
  intro x hx
  rw [h.move_mk]
  apply congrArg f
  symm
  exact DoubleCoset.eq.mpr ⟨1,Γ.one_mem,_,(hi x hx).2,by group⟩

end Transport

end
end ACSP.ClassSet

