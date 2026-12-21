import ACSP.ClassSubrepresentation

/-! # The central character has finite image and is trivial on rational scalars -/
namespace ACSP.ClassSet
open Filter Topology Weil Picard DoubleCoset
noncomputable section
variable {A K X : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Field K] [CharZero K] [AddCommGroup X] [Module K X]
    {Γ : Subgroup A} {π : A →* X ≃ₗ[K] X}
local notation "R" => regular A K

variable {e : K ≃+* ℂ} (J : Realization Γ π e)
    {T : Type} [Group T] [TopologicalSpace T] (s : T →* A)

structure FiniteCharacter (J : Realization Γ π e) (s : T →* A) where
  χ : T →* ℂˣ
  smooth : IsLocallyConstant χ
  finite : (Set.range χ).Finite
  trivial : ∀ u, s u ∈ Γ → χ u = 1
  scalar : ∀ u x a, J.forms x (a*s u) = (χ u).val * J.forms x a

omit [CharZero K] [IsTopologicalGroup A] in
theorem Realization.nonzero [Nontrivial X] : ∃ x, J.forms x 1 ≠ 0 := by
  obtain ⟨x,hx⟩ := exists_ne (0 : X)
  have nz : J.forms x ≠ 0 := fun eq => hx (J.inj (eq.trans (map_zero _).symm))
  obtain ⟨a,h⟩ := Function.ne_iff.mp nz
  exact ⟨π a x,by rw [J.right,one_mul]; exact h⟩

omit [CharZero K] [IsTopologicalGroup A] in
theorem Realization.character [Nontrivial X] (ct : Continuous s)
    (central : ∀ u, ∃ c : Kˣ, ∀ x, π (s u) x = c.val • x) :
    Nonempty (FiniteCharacter J s) := by
  choose c hc using central
  let w (u : T) := Units.map e.toMonoidHom (c u)
  have eq (u : T) (x : X) (a : A) : J.forms x (a*s u) = (w u).val * J.forms x a := by
    rw [← J.right,hc,map_smulₛₗ,Pi.smul_apply,smul_eq_mul]
    rfl
  obtain ⟨x,nz⟩ := J.nonzero
  have coord (u : T) : J.forms x (s u) = (w u).val * J.forms x 1 := by
    simpa only [one_mul] using eq u x 1
  let χ : T →* ℂˣ := {
    toFun := w
    map_one' := by
      apply Units.ext
      apply mul_right_cancel₀ nz
      rw [← coord,map_one,Units.val_one,one_mul]
    map_mul' := by
      intro u v
      apply Units.ext
      apply mul_right_cancel₀ nz
      rw [← coord,map_mul,eq,coord,Units.val_mul,mul_left_comm,mul_assoc] }
  have inj : Function.Injective (fun z : ℂˣ => z.val * J.forms x 1) :=
    fun _ _ h => Units.ext (mul_right_cancel₀ nz h)
  refine ⟨⟨χ,?_,?_,?_,eq⟩⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro u
    have h := (J.smooth x).comp_continuous ct
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp h u] with v hv
    apply inj
    change (w v).val * J.forms x 1 = (w u).val * J.forms x 1
    rw [← coord,← coord]
    have r : J.forms x (1*s v) = J.forms x (1*s u) := congrFun hv 1
    simpa only [one_mul] using r
  · apply ((J.finite x).preimage inj.injOn).subset
    rintro _ ⟨u,rfl⟩
    exact ⟨s u,coord u⟩
  intro u hu
  apply Units.ext
  apply mul_right_cancel₀ nz
  change (w u).val * J.forms x 1 = (1:ℂˣ).val * J.forms x 1
  rw [← coord,Units.val_one,one_mul]
  simpa using J.left _ hu x 1

end
end ACSP.ClassSet

