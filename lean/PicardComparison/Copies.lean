import ACSP.SnapperConnecting
import ACSP.CoherentEulerIso

/-! # Descent through a filtration by copies of one sheaf

The bottom nonzero group survives in the first subobject. The top
nonzero group survives by surjection onto the last quotient.
-/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Inversion.ProjectivePair.Cech
noncomputable section
set_option maxHeartbeats 1800000
variable {k : Type} [Field k] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k))
    {L M : X.Modules}

inductive Copies (L : X.Modules) : X.Modules → Prop where
  | one {M : X.Modules} (e : M ≅ L) : Copies L M
  | step {S : ShortComplex X.Modules} (e : S.ShortExact)
      (a : Copies L S.X₁) (b : Copies L S.X₃) : Copies L S.X₂

local notation "Z" => (fun N n => Subsingleton (sheafGroup p N n))

theorem Copies.vanish (h : Copies L M) (n : ℕ) (z : Z L n) : Z M n := by
  induction h with
  | one e => exact (cohomologyIso p n e).toEquiv.subsingleton_congr.mpr z
  | @step S e _ _ a b =>
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨u,rfl⟩ := (exact_middle p e n x).mp (b.elim _ _)
    rw [a.elim u 0,map_zero]

theorem Copies.bottom (h : Copies L M) (n : ℕ) (z : Z M n)
    (lo : ∀ i, i < n → Z L i) : Z L n := by
  induction h with
  | one e => exact (cohomologyIso p n e).toEquiv.subsingleton_congr.mp z
  | @step S e _ b ih _ =>
    apply ih
    cases n with
    | zero => exact ⟨fun x y => initial p e (z.elim _ _)⟩
    | succ n =>
      refine subsingleton_of_forall_eq 0 fun x => ?_
      obtain ⟨u,rfl⟩ := (exact_left p e n x).mp (z.elim _ _)
      rw [(b.vanish p n (lo n (by omega))).elim u 0,map_zero]

theorem Copies.top (h : Copies L M) (n : ℕ) (z : Z M n)
    (hi : Z L (n+1)) : Z L n := by
  induction h with
  | one e => exact (cohomologyIso p n e).toEquiv.subsingleton_congr.mp z
  | @step S e a _ _ ih =>
    apply ih
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨u,rfl⟩ := (exact_right p e n x).mp ((a.vanish p _ hi).elim _ _)
    rw [z.elim u 0,map_zero]

theorem Copies.descend (h : Copies L M) (q d : ℕ)
    (bd : ∀ i, d < i → Z L i) (van : ∀ i, i ≠ q → Z M i) :
    ∀ i, i ≠ q → Z L i := by
  have below (i : ℕ) (lt : i < q) : Z L i := by
    induction i using Nat.strong_induction_on with
    | h i ih => exact h.bottom p i (van i lt.ne) fun j hj => ih j hj (hj.trans lt)
  have above (n i : ℕ) (lt : q < i) (b : d < i+n) : Z L i := by
    induction n generalizing i with
    | zero => exact bd i b
    | succ n ih => exact h.top p i (van i lt.ne') (ih _ (by omega) (by omega))
  intro i ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact below i lt
  · exact above (d+1) i gt (by omega)

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.Copies.descend
