import ACSP.CurvePoleTranslate

/-! # Linear translation lifts for every positive level -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n : ℕ}

variable [IsAlgClosed k]

omit [CharP k 2] [IsAlgClosed k] in
theorem read_add (z w : Space k n) (x y : k) :
    read (z+w) x y = read z x y + read w x y := by
  change (z.1.val+w.1.val).eval x + y * (z.2.val+w.2.val).eval x = _
  rw [eval_add,eval_add,read,read]
  ring

theorem lifts (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] (pos : 0 < n) :
    Lifts k n := by
  intro u kill
  cases u with
  | zero =>
    exact ⟨LinearMap.id,fun z P => by rw [← Point.zero_def,add_zero]; rfl⟩
  | some a b h =>
    obtain ⟨j,nj,hj⟩ := principal h kill
    obtain ⟨H,e,nz⟩ := multiplier h hj
    choose F inf neg val using translate h hj nj e pos
    let L : Space k n →ₗ[k] Space k n := {
      toFun := F
      map_add' := by
        intro z w
        apply determined {a}
        intro x nx y p
        have ne : ¬(x = a ∧ y = (E k).toAffine.negY a b) :=
          fun e => nx (Finset.mem_singleton.mpr e.1)
        rw [read_add,val _ p ne,val _ p ne,val _ p ne,read_add,mul_add]
      map_smul' := by
        intro c z
        apply determined {a}
        intro x nx y p
        have ne : ¬(x = a ∧ y = (E k).toAffine.negY a b) :=
          fun e => nx (Finset.mem_singleton.mpr e.1)
        rw [read_scale,val _ p ne,val _ p ne,read_scale,RingHom.id_apply,mul_left_comm] }
    refine ⟨L,fun z P => ?_⟩
    change vanishes (F z) P ↔ _
    cases P with
    | zero =>
      rw [← Point.zero_def,zero_add]
      exact inf z
    | some x y p =>
      by_cases ne : x = a ∧ y = (E k).toAffine.negY a b
      · have eq : Point.some x y p = -Point.some a b h := by
          rw [Point.neg_some,Point.some.injEq]
          exact ne
        rw [eq,neg_add_cancel]
        exact neg z
      rw [Point.add_some ne]
      change read (F z) x y = 0 ↔ read z _ _ = 0
      rw [val _ p ne,mul_eq_zero,or_iff_right (nz p ne)]

def translatedSections {p : ℕ} (odd : Odd p) (pull : ∀ n : ℕ, Pulls k p n) :
    CurveSections k p :=
  sections odd (fun n => lifts k (pow_pos odd.pos n)) pull

end
end ACSP.Inversion.HamiltonCurve.Pole
