import ACSP.TransvectionPath

/-! # Splitting of the entire symplectic extension from a single plane -/
namespace ACSP.Sp
open Matrix Kernel Kernel.CircleExtension
open scoped Matrix commutatorElement
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

namespace RankOne
open Kernel.Relations
variable [CharZero K] (i : I)
local notation "H" => GroupSp I K

variable [MeasurableSpace (GroupSp I K)] (c : localCocycles (GroupSp I K))
local notation "M" => CircleExtension c

local notation "V" => Vec I K
local notation "E" => axis i K
local notation "F" => dualAxis i K

local notation "L" => liftV i c
local notation "B" => Submodule K (Vec I K)

local notation "N" => mixed i c

variable (tor : ∀ a b, T i c a * T i c b = T i c (a*b))

open Filter

theorem generic_start {U : B} {v w : V} (hw : w ∈ U) (nz : form w v ≠ 0)
    (s : Finset (M)) (hs : ∀ g ∈ s, g ∈ directions i c U) :
    ∃ x ∈ U, ∀ g ∈ s, form (act (proj g) x) v ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,U.zero_mem,by simp⟩
  | @insert g s _ ih =>
    obtain ⟨x,hx,e⟩ := ih (fun h hh => hs h (Finset.mem_insert_of_mem hh))
    let y := act (proj g)⁻¹ w
    have hy : y ∈ U := by
      have h := dir_preserves i c ((directions i c U).inv_mem
        (hs g (Finset.mem_insert_self _ _))) hw
      rwa [map_inv] at h
    have many : ∀ᶠ t : K in cofinite, ∀ h ∈ insert g s,
        form (act (proj h) (x+t • y)) v ≠ 0 := by
      apply (eventually_all_finset _).mpr
      intro h hh
      simp only [act_add,act_smul,form_add,form_smul]
      by_cases z : form (act (proj h) y) v = 0
      · rcases Finset.mem_insert.mp hh with rfl|mem
        · unfold y at z
          rw [act_back] at z
          exact (nz z).elim
        simp only [z,mul_zero,add_zero]
        exact Eventually.of_forall (fun _ => e _ mem)
      filter_upwards [eventually_cofinite_ne
        (-form (act (proj h) x) v / form (act (proj h) y) v)] with t ht
      intro eq
      exact ht ((eq_div_iff z).mpr (eq_neg_of_add_eq_zero_right eq))
    obtain ⟨t,ht⟩ := many.exists
    exact ⟨_,U.add_mem hx (U.smul_mem t hy),ht⟩

include tor
theorem path_reduction {U : B} {v w : V} (hv : v ∈ U) (hw : w ∈ U)
    (nz : form w v ≠ 0) {g : M} (hg : g ∈ directions i c U) (one : proj g = 1) :
    g ∈ directions i c (cut U v) := by
  obtain ⟨s,hs,_,p⟩ := path i c tor hv hg
  obtain ⟨x,hx,h⟩ := generic_start i c hw nz s hs
  have f := p x hx h
  have comm := Subgroup.mem_center_iff.mp (central c (MonoidHom.mem_ker.mpr one))
    (edge i c v x)⁻¹
  rwa [one,act_one,comm,inv_mul_cancel_right] at f

theorem all_directions (U : B) : Faithful i c U := by
  induction U using WellFoundedLT.induction with
  | ind U ih =>
    by_cases ex : ∃ v ∈ U, v ≠ (0 : V)
    · obtain ⟨v,hv,nv⟩ := ex
      by_cases partner : ∃ w ∈ U, form w v ≠ 0
      · obtain ⟨w,hw,nz⟩ := partner
        have ne : form v w ≠ 0 := by rw [skew]; exact neg_ne_zero.mpr nz
        intro g hg one
        exact ih _ (cut_lt hw ne) g (path_reduction i c tor hv hw nz hg one) one
      obtain ⟨w,nw⟩ := nonorthogonal nv
      have ru : ∀ b ∈ cut U w, form v b = 0 := by
        intro b hb
        rw [skew,neg_eq_zero]
        exact Classical.byContradiction fun ne => partner ⟨b,hb.1,ne⟩
      exact radical_faithful i c nw ru (fun _ hb => hb.2) (cut_cover hv nw)
        (ih _ (cut_lt hv nw))
    intro g hg _
    refine dir_induction i c hg (P := fun y => y = 1) rfl ?_
    intro v hv a y _ h
    have e : v = 0 := Classical.byContradiction fun ne => ex ⟨v,hv,ne⟩
    rw [e,liftV_zero,one_mul,h]

theorem symplectic_section : ∃ σ : H →* CircleExtension c, ∀ x, proj (σ x) = x :=
  section_of_faithful i c (all_directions i c tor ⊤)

omit tor in
theorem plane_splitting : PlaneSplitting i K := fun b h => symplectic_section i b h

end RankOne

end
end ACSP.Sp

