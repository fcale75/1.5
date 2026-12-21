import ACSP.RationalSimilitudes

/-!
# The two characters on the full principal subgroup

The determinant is a unit because the same integral entry
condition holds for the inverse. On the other summand the
determinant is the cube of the multiplier divided by this unit.
-/
namespace ACSP.Picard.Sim
open Matrix Shear NumberField
open scoped Matrix
noncomputable section
variable {t q : ℕ} [Fact t.Prime]
variable {I : Type}
local notation "O" => PadicInt.subring t
local notation "G" => GroupAt ℚ_[t] I

theorem norm_of_level (χ : G →* ℚ_[t]ˣ)
    (bounded : ∀ x ∈ fullLevel t I q, ‖(χ x).val‖ ≤ 1)
    {g : G} (h : g ∈ fullLevel t I q) : ‖(χ g).val‖ = 1 := by
  have e := bounded _ ((fullLevel t I q).inv_mem h)
  rw [map_inv,Units.val_inv_eq_inv_val,norm_inv] at e
  exact le_antisymm (bounded g h) ((inv_le_one₀ (norm_pos_iff.mpr (χ g).ne_zero)).mp e)

theorem full_units {g : G} (h : g ∈ fullLevel t I q) :
    ‖g.1.val‖ = 1 ∧ ∀ i, ‖(g.2 i).val.det‖ = 1 := by
  constructor
  · refine norm_of_level (MonoidHom.fst _ _) ?_ h
    intro x hx
    obtain ⟨a,e⟩ := (mem_full.mp hx).1
    change ‖x.1.val‖ ≤ 1
    rw [e]
    exact (1 + (t : O)^(2*q+2) * a : O).property
  intro i
  let χ : G →* ℚ_[t]ˣ := GeneralLinearGroup.det.comp
    ((Pi.evalMonoidHom (fun _ : I => GL (Fin 3) ℚ_[t]) i).comp (MonoidHom.snd _ _))
  refine norm_of_level χ ?_ h
  intro x hx
  obtain ⟨A,e⟩ := (mem_full.mp hx).2 i
  change ‖(x.2 i).val.det‖ ≤ 1
  rw [e,entry,← RingHom.map_det]
  exact (1 + (t : O)^(2*q+2) • A).det.property

variable {K : Type} [Field K] [StarRing K] [Algebra ℚ K]

theorem similitude_norm {H : Mat K} (nd : H.det ≠ 0) {x : Pairs K} (h : x ∈ GU H) :
    x.2.val.det * star x.2.val.det = (algebraMap ℚ K x.1.val)^3 := by
  change preservesUpTo H x at h
  unfold preservesUpTo at h
  have e := congrArg Matrix.det h
  rw [det_mul,det_mul,det_transpose,← RingHom.map_det,det_smul,Fintype.card_fin] at e
  apply mul_right_cancel₀ nd
  rw [mul_right_comm]
  exact e

theorem split_units {H : Mat K} (nd : H.det ≠ 0) {x : Pairs K} (h : x ∈ GU H)
    {σ : I → K →+* ℚ_[t]} {C : I → GL (Fin 3) ℚ_[t]} (hx : atSplit σ C x ∈ fullLevel t I q) :
    ‖algebraMap ℚ ℚ_[t] x.1.val‖ = 1 ∧ ∀ i,
      ‖σ i x.2.val.det‖ = 1 ∧ ‖σ i (star x.2.val.det)‖ = 1 := by
  obtain ⟨m,d⟩ := full_units hx
  change ‖algebraMap ℚ ℚ_[t] x.1.val‖ = 1 at m
  refine ⟨m,fun i => ?_⟩
  have e := d i
  rw [atSplit_det] at e
  refine ⟨e,?_⟩
  have u := congrArg (fun y => ‖σ i y‖) (similitude_norm nd h)
  have scalar : σ i (algebraMap ℚ K x.1.val) = algebraMap ℚ ℚ_[t] x.1.val := by
    simp
  rw [map_mul,norm_mul,e,one_mul,map_pow,scalar,norm_pow,m,one_pow] at u
  exact u

end
end ACSP.Picard.Sim
