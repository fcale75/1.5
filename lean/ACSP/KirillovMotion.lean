import ACSP.KirillovElementary
import ACSP.PrincipalCharacterPeriod

/-! # Upper unipotents move every nonzero vector in an infinite dimensional factor -/
namespace ACSP.ClassSet.Kirillov
open Matrix IsUltrametricDist
noncomputable section
variable {P : Type} [NontriviallyNormedField P]
local notation "G" => GL (Fin 2) P

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {τ : GL (Fin 2) P →* Y ≃ₗ[ℂ] Y} {p : Pˣ}

open Picard Weil Topology Filter

theorem continuous_lower : Continuous (lower (P := P)) := by
  apply Units.continuous_iff.mpr
  constructor <;> apply continuous_matrix <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [lower] <;> fun_prop

theorem fixes_special (sm : Smooth τ) {x : Y} (fixed : ∀ a : P, τ (upper a) x = x)
    (g : G) (d : GeneralLinearGroup.det g = 1) : τ g x = x := by
  have zero : lower (0:P) = 1 := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lower]
  have h := ((sm x).comp_continuous continuous_lower).eventually_eq 0
  obtain ⟨δ,pos,sub⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨b,nz,lt⟩ := NormedField.exists_norm_lt P pos
  have lo : τ (lower b) x = x := by
    have e : τ (lower b) x = τ (lower 0) x := sub (by rwa [Metric.mem_ball,dist_zero_right])
    rwa [zero,map_one] at e
  exact special_from_roots (stabilizer τ x) fixed
    (lower_from_upper _ fixed (norm_pos_iff.mp nz) lo) g d

variable [LocallyCompactSpace (GL (Fin 2) P)] [TotallyDisconnectedSpace (GL (Fin 2) P)]

theorem upper_motion (sm : Smooth τ) (adm : Admissible τ)
    (ir : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤) (inf : ¬ FiniteDimensional ℂ Y)
    {x : Y} (nx : x ≠ 0) : ∃ a : P, τ (upper a) x ≠ x := by
  by_contra! all
  have near : ∀ᶠ g in 𝓝 (1 : G), τ g x = x := by
    filter_upwards [(sm x).eventually_eq 1] with g hg
    exact hg.trans (by simp)
  obtain ⟨U,cp,fix⟩ := compact_level near
  let V := fixedSpace τ U.toSubgroup
  let W : Submodule ℂ Y := {
    carrier := {z | ∀ g : G, τ g z ∈ V}
    zero_mem' := fun _ => by simp
    add_mem' := fun {z y} hz hy g => by rw [map_add]; exact V.add_mem (hz g) (hy g)
    smul_mem' := fun c z hz g => by rw [map_smul]; exact V.smul_mem c (hz g)
  }
  have stable : Stable τ W := by
    intro g z hz t
    rw [← LinearEquiv.mul_apply,← map_mul]
    exact hz _
  have mem : x ∈ W := by
    intro g t ht
    have d : GeneralLinearGroup.det (g⁻¹*t*g*t⁻¹) = 1 := by
      simp only [map_mul,map_inv]
      rw [mul_right_comm _ (GeneralLinearGroup.det t),inv_mul_cancel,one_mul,mul_inv_cancel]
    have eq := fixes_special sm all _ d
    rw [map_mul,map_inv,LinearEquiv.mul_apply,
      show (τ t)⁻¹ x = x from (τ t).injective (by
        rw [← LinearEquiv.mul_apply,mul_inv_cancel,show τ t x = x from fix ht]; rfl),
      map_mul,map_mul,map_inv,LinearEquiv.mul_apply,LinearEquiv.mul_apply] at eq
    simpa only [← LinearEquiv.mul_apply,mul_inv_cancel_left] using
      congrArg (τ g) eq
  have top := ir W stable ((Submodule.ne_bot_iff _).mpr ⟨x,mem,nx⟩)
  have : FiniteDimensional ℂ V := adm U cp
  apply inf
  apply FiniteDimensional.of_surjective V.subtype
  intro z
  have hz : z ∈ W := by rw [top]; trivial
  exact ⟨⟨z,by simpa using hz 1⟩,rfl⟩

end
end ACSP.ClassSet.Kirillov
