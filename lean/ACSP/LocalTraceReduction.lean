import ACSP.LocalTransfer
import ACSP.WildTraces

/-! # Two local characters from a characteristic zero trace comparison -/
namespace ACSP.TwoLines
open Matrix OddDivision IsUltrametricDist
noncomputable section
variable {K k W : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    [Field k] [Group W] {ρ : W →* GL (Fin 2) (order K)} {α β : W →* Kˣ}

theorem split_determinant
    (tr : ∀ g, (ρ g).val.trace.val = (α g).val + (β g).val) (g : W) :
    (ρ g).val.det.val = (α g).val * (β g).val := by
  have d := congrArg (order K).subtype (Hecke.Wild.twice_det (ρ g).val)
  have s := tr (g^2)
  rw [_root_.map_pow,_root_.map_pow,_root_.map_pow,Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val] at s
  simp only [map_mul,map_ofNat,map_sub,_root_.map_pow,Subring.subtype_apply,tr,s] at d
  apply mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0)
  rw [d]
  ring

omit [CharZero K] in
theorem bounded_root {x y : K} (sum : ‖x+y‖ ≤ 1) (prod : ‖x*y‖ ≤ 1) : ‖x‖ ≤ 1 := by
  by_contra! big
  have low : ‖y‖ ≤ 1 := by
    rw [norm_mul] at prod
    exact (le_mul_of_one_le_left (norm_nonneg _) big.le).trans prod
  have eq : x = x+y + -y := by abel
  exact big.not_ge (calc
    ‖x‖ = ‖x+y + -y‖ := congrArg norm eq
    _ ≤ 1 := (norm_add_le_max _ _).trans (max_le sum (by simpa using low)))

theorem bounded_character
    (tr : ∀ g, (ρ g).val.trace.val = (α g).val + (β g).val) (g : W) :
    (α g).val ∈ order K :=
  bounded_root (y := (β g).val) (by rw [← tr]; exact (ρ g).val.trace.property)
    (by rw [← split_determinant tr]; exact (ρ g).val.det.property)

def unit_lift (α : W →* Kˣ) (h : ∀ g, (α g).val ∈ order K) : W →* (order K)ˣ where
  toFun g := ⟨⟨_,h g⟩,⟨_,h g⁻¹⟩,Subtype.ext (by
    change (α g).val * (α g⁻¹).val = 1
    rw [map_inv]; exact (α g).val_inv),Subtype.ext (by
    change (α g⁻¹).val * (α g).val = 1
    rw [map_inv]; exact (α g).inv_val)⟩
  map_one' := Units.ext (Subtype.ext (congrArg Units.val (map_one α)))
  map_mul' a b := Units.ext (Subtype.ext (congrArg Units.val (map_mul α a b)))

theorem reduced_pair {P : Type} [Field P] {p : ℕ} {I : Subgroup W}
    (σ : order K →+* k) (χ : Pˣ →* Kˣ)
    (tr : ∀ g, (ρ g).val.trace.val = (α g).val + (β g).val)
    (recip : ∃ w ∈ I, ∃ s : Pˣ, s.val = 1 + (p:P) ∧ χ s = α w / β w) :
    ∃ a b : W →* kˣ,
      (∀ g, (GeneralLinearGroup.map σ (ρ g)).val.trace = (a g).val + (b g).val) ∧
      (∀ g, (GeneralLinearGroup.map σ (ρ g)).val.det = (a g).val * (b g).val) ∧
      ∃ w ∈ I, Corresponds p σ χ (a w / b w) := by
  let A := unit_lift α (bounded_character tr)
  let B := unit_lift β (bounded_character (ρ := ρ) (β := α) (fun g => (tr g).trans (add_comm _ _)))
  let red := Units.map σ.toMonoidHom
  refine ⟨red.comp A,red.comp B,?_,?_,?_⟩
  · intro g
    have e : (ρ g).val.trace = (A g).val + (B g).val := Subtype.ext (tr g)
    change (σ.mapMatrix (ρ g).val).trace = σ (A g).val + σ (B g).val
    rw [← map_add,← e]
    simp [trace_fin_two]
  · intro g
    have e : (ρ g).val.det = (A g).val * (B g).val := Subtype.ext (split_determinant tr g)
    change (σ.mapMatrix (ρ g).val).det = σ (A g).val * σ (B g).val
    rw [← map_mul,← e,RingHom.map_det]
  obtain ⟨w,hw,s,hs,eq⟩ := recip
  refine ⟨w,hw,s,(A w / B w).val,hs,?_,?_⟩
  · rw [eq]
    let u := Units.map (order K).subtype.toMonoidHom
    have ha : u (A w) = α w := Units.ext rfl
    have hb : u (B w) = β w := Units.ext rfl
    change (u (A w / B w)).val = _
    rw [map_div,ha,hb]
  exact congrArg Units.val (map_div red (A w) (B w))

end
end ACSP.TwoLines
