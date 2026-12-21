import ACSP.MilnorFromLaws
import ACSP.SymplecticLevel

/-! # Six translates on the plane and regularity on the open Bruhat cell -/
namespace ACSP.Milnor
noncomputable section
variable {K L : Type} [Field K] [Field L]
open Matrix Sp Kubota
local notation "G" => GroupSp (Fin 1) K
local notation "o₀" => (0 : Fin 1)

theorem avoid_six (p : Fin 6 → Fin 7 → Prop)
    (unique : ∀ r i j, ¬ p r i → ¬ p r j → i = j) : ∃ i, ∀ r, p r i := by
  by_contra! bad
  choose f hf using bad
  have inj : Function.Injective f := fun i j e => unique _ i j (hf i) (e.symm ▸ hf j)
  have h := Fintype.card_le_of_injective f inj
  simp at h

theorem six_by_points {U : Set (GroupSp (Fin 1) K)} {S : Subgroup (GroupSp (Fin 1) K)}
    (z : Fin 7 → G) (uniq : ∀ g ∈ S, ∀ i j, g*z i ∉ U → g*z j ∉ U → i = j) :
    SixTranslates U S := by
  intro a ha b hb d hd e he f hf
  let m : Fin 6 → G := ![1,a,b,d,e,f]
  have inS (i : Fin 6) : m i ∈ S := by fin_cases i <;> simp [m,ha,hb,hd,he,hf]
  obtain ⟨i,h⟩ := avoid_six (fun r j => m r * z j ∈ U) (fun r => uniq _ (inS r))
  exact ⟨z i,by simpa [m] using h 0,h 1,h 2,h 3,h 4,h 5⟩

def cell (K : Type) [Field K] : Set (GroupSp (Fin 1) K) := {g | C g ≠ 0}

theorem row_after (g : G) (t : K) : C (g * RankOne.y o₀ t) = C g + D g * t := by
  rw [C_mul,y_entry,show A (RankOne.y o₀ t) = 1 from
    (show (1 : Matrix (Fin 1) (Fin 1) K) 0 0 = 1 by simp),mul_one]

theorem six_cell [CharZero K] : SixTranslates (cell K) ⊤ := by
  apply six_by_points (fun i => RankOne.y o₀ (i.val:K))
  intro g _ i j h k
  have a := not_not.mp h
  have b := not_not.mp k
  rw [row_after] at a b
  have d : D g ≠ 0 := by
    intro z
    rw [z,zero_mul,add_zero] at a
    exact (right_ne_zero_of_mul ((upper_det a).trans_ne one_ne_zero)) z
  have e := mul_left_cancel₀ d (add_left_cancel (a.trans b.symm))
  apply Fin.ext
  exact_mod_cast e

open Topology Filter
variable {P : Type} [NontriviallyNormedField P]
local notation "H" => GroupSp (Fin 1) P
attribute [local instance] Sp.symplectic_topology

theorem open_cell : IsOpen (cell P) :=
  isOpen_ne_fun (show Continuous (C (K := P)) from continuous_subtype_val.matrix_elem _ _)
    continuous_const

theorem X_continuous {g : GroupSp (Fin 1) P} (h : g ∈ cell P) :
    ContinuousAt X g := by
  apply Units.isEmbedding_val₀.isInducing.continuousAt_iff.mpr
  have ct : Continuous (C (K := P)) := continuous_subtype_val.matrix_elem _ _
  apply ct.continuousAt.congr
  filter_upwards [open_cell.mem_nhds h] with x hx
  exact (X_lower hx).symm

theorem plane_regular : RegularOn (planeLaw P) (cell P) := by
  intro g hg k hk e
  let l := fun p : H × H => X p.1 / X (p.1*p.2)
  let r := fun p : H × H => X p.2 / X (p.1*p.2)
  have t : ContinuousAt (fun p : H × H => X (p.1*p.2)) (g,k) :=
    (X_continuous e).comp (x := (g,k)) (f := fun p : H × H => p.1*p.2) continuous_mul.continuousAt
  have a : ContinuousAt (fun p : H × H => X p.1) (g,k) :=
    (X_continuous hg).comp (x := (g,k)) (f := Prod.fst) continuous_fst.continuousAt
  have b : ContinuousAt (fun p : H × H => X p.2) (g,k) :=
    (X_continuous hk).comp (x := (g,k)) (f := Prod.snd) continuous_snd.continuousAt
  refine ⟨1,fun _ => l,fun _ => r,fun _ => a.div' t,fun _ => b.div' t,?_⟩
  exact Eventually.of_forall fun y => by simp [planeLaw,ratio,l,r]

end
end ACSP.Milnor
