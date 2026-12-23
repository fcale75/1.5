import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundPush
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundExists
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pic

/-! # Regularity under the iterates of a polarized endomorphism

The regularity of a fixed line raised to the m-th power grows at most
linearly with m. Under pushforward, each application of f divides the
bound by four, up to an additive constant independent of the bundle.
-/
namespace ACSP.PicardDual
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence ModSh
noncomputable section
set_option maxHeartbeats 1200000
variable {X : Scheme.{0}} {H L : X.Line}

theorem linear_bound (pol : H.Polarized) (L : X.Line) :
    ∃ b : ℤ, 0 ≤ b ∧ ∀ m : ℕ, (L^m).toMod.Regular H (b + b*m) := by
  obtain ⟨a,ha,r⟩ := (1 : X.Line).fp.exists_regular pol
  obtain ⟨c,hc⟩ := L.vb.regular_tensor_fixed pol
  let b := max a c
  refine ⟨b, by dsimp [b]; omega, ?_⟩
  intro m
  induction m with
  | zero => simpa using r.mono (le_max_left a c)
  | succ n ih =>
    have e := (L^n).toMod.tensorTwist L
    rw [pow_succ', LineBundle.toMod_mul]
    refine ((hc (L^n).fp.qc ih).of_equiv e).mono ?_
    rw [Nat.cast_succ,mul_add,mul_one]
    have : c ≤ b := le_max_right _ _
    omega

def iterate (f : X ⟶ X) : ℕ → (X ⟶ X) :=
  Nat.rec (motive := fun _ => X ⟶ X) (𝟙 X) (fun _ g => g ≫ f)

theorem iterate_succ (f : X ⟶ X) (n : ℕ) :
    iterate f (n+1) = iterate f n ≫ f := rfl

variable (f : X ⟶ X)

theorem iterate_pull {q : ℕ} (e : f.picMap (X.pic L) = q • X.pic L) (n : ℕ) :
    (iterate f n).picMap (X.pic L) = (q^n) • X.pic L := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    rw [iterate_succ, ← Scheme.Hom.picMap_picMap,e,map_nsmul,ih,← mul_smul,pow_succ']

theorem iterate_finite [IsFinite f] (n : ℕ) : IsFinite (iterate f n) := by
  induction n with
  | zero => exact inferInstanceAs (IsFinite (𝟙 X))
  | succ n ih => rw [iterate_succ]; infer_instance

theorem iterate_surjective [Surjective f] (n : ℕ) : Surjective (iterate f n) := by
  induction n with
  | zero => exact inferInstanceAs (Surjective (𝟙 X))
  | succ n ih => rw [iterate_succ]; infer_instance

theorem push_bound [IsFinite f] [Flat f] (pol : H.Polarized)
    (e : f.picMap (X.pic H) = (4:ℕ) • X.pic H) :
    ∃ b : ℤ, ∀ n, (X.𝒪.self.fwd (iterate f n)).HasBound H b := by
  have t : (f.lineMap H).Isomorphic (H ^ (4:ℤ)) := by
    rw [← X.pic_eq,← Scheme.Hom.picMap_pic,show (4:ℤ) = ((4:ℕ) : ℤ) from rfl,
       zpow_natCast,X.pic_pow]
    exact e
  obtain ⟨C,hC,push⟩ := LineBundle.Polarized.bound_push f pol pol t (by decide)
  have v : X.𝒪.self.VB := (1 : X.Line).vb
  obtain ⟨a,ha,ra⟩ := v.exists_bound pol
  let b := a+2*C
  refine ⟨b,?_⟩
  intro n
  induction n with
  | zero =>
    have j := X.𝒪.self.fwdId
    exact (HasBound.mk (ra.vb.of_equiv j) (ra.regular.of_equiv j)
      (ra.regular_dual.of_equiv j.dual)).mono (by dsimp [b]; omega)
  | succ n ih =>
    have h := push (d := b-C) ih (by dsimp [b]; omega)
    rw [sub_add_cancel] at h
    have j := X.𝒪.self.fwdComp (iterate f n) f
    exact ⟨h.vb.of_equiv j,h.regular.of_equiv j,h.regular_dual.of_equiv j.dual⟩

end
end ACSP.PicardDual
#print axioms ACSP.PicardDual.push_bound
