import ACSP.LocalProductValue
import ACSP.LineFrameTensorBasis
import ACSP.DeckClassCharacter

/-! # Nonvanishing of sections of tensor products -/
namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory
open Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem PointFrames
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
variable {X Y : Scheme.{0}} {M N L : X.Modules}
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- The nonvanishing locus of a section of an invertible sheaf. -/
def locus (M : X.Modules) (s : Γ(M,⊤)) : Set X := {x | GeneratesNear M x s}

theorem locus_mul (T : TensorPairing M N L) (h : locallyFreeOne M) (g : locallyFreeOne N)
    (s : Γ(M,⊤)) (t : Γ(N,⊤)) :
    locus L (T.mul ⊤ s t) = locus M s ∩ locus N t := by
  ext x
  obtain ⟨U,hx,e,he⟩ := h x
  obtain ⟨V,hv,f,hf⟩ := g x
  let W := U ⊓ V
  have m : x ∈ W := ⟨hx,hv⟩
  have j : W ≤ ⊤ := le_top
  obtain ⟨a,ha⟩ := (he W inf_le_left).2 (res M j s)
  obtain ⟨b,hb⟩ := (hf W inf_le_right).2 (res N j t)
  dsimp only at ha hb
  have u := frame_restrict he (inf_le_left : W ≤ U)
  have v := frame_restrict hf (inf_le_right : W ≤ V)
  change GeneratesNear L x _ ↔ GeneratesNear M x s ∧ GeneratesNear N x t
  rw [← generates_restrict j x m, ← generates_restrict j x m s, ← generates_restrict j x m t]
  change GeneratesNear L x (res L j (T.mul ⊤ s t)) ↔
    GeneratesNear M x (res M j s) ∧ GeneratesNear N x (res N j t)
  rw [← T.natural, ← ha, ← hb, map_smul (T.mul W), LinearMap.smul_apply, map_smul, ← mul_smul,
    generates_basic (product_frame T u v), generates_basic u, generates_basic v, X.basicOpen_mul]
  rfl

def cuts (R : PicardSystem X A) (a : A) (U : Set X) : Prop :=
  ∃ s : Γ(R.rep a,⊤), locus _ s = U

theorem cuts.add {R : PicardSystem X A} {a b : A} {U V : Set X}
    (h : cuts R a U) (g : cuts R b V) : cuts R (a+b) (U ∩ V) := by
  obtain ⟨s,rfl⟩ := h
  obtain ⟨t,rfl⟩ := g
  exact ⟨_,locus_mul (R.product a b) (R.line a) (R.line b) s t⟩

theorem cuts.power {R : PicardSystem X A} {a : A} {U : Set X}
    (h : cuts R a U) {n : ℕ} (pos : 0 < n) : cuts R (n • a) U := by
  induction n, pos using Nat.le_induction with
  | base => rw [show Nat.succ 0 = 1 from rfl, one_smul]; exact h
  | succ n _ ih => simpa only [succ_nsmul, Set.inter_self] using ih.add h

end
end ACSP.Polarization
