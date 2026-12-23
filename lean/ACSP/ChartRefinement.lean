import ACSP.EulerUniformDenominator
import ACSP.EulerPullPowers
import ACSP.AmpleBySections

namespace ACSP.Polarization.Finiteness
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem PointFrames
noncomputable section
set_option maxHeartbeats 1800000
variable {X : Scheme.{0}} {L H : X.Modules} {U V : X.Opens}
    {B : Type} [AddCommGroup B] {Q : PicardSystem X B} {a : B}

theorem cut_frame {s : Γ(H,⊤)} (h : locus H s = U) :
    FrameOn H U (LocalFrameMap.res _ le_top s) :=
  frame_of_near fun x hx => (generates_restrict le_top x hx s).mpr
    (show x ∈ locus H s by rw [h]; exact hx)

variable [CompactSpace X] [AlgebraicGeometry.IsIntegral X]

theorem basic_cut (c : cuts Q a U) (ne : (U : Set X).Nonempty) (b : Γ(X,U)) :
    ∃ m : ℕ, 0 < m ∧ cuts Q (m • a) (X.basicOpen b) := by
  obtain ⟨s,hs⟩ := c
  choose t ht using Euler.section_power Q a s
  have localEq (x : X) : ∃ V : X.Opens, x ∈ V ∧ IsAffineOpen V ∧
      ∃ f : Γ(X,V), X.basicOpen f = V ⊓ U ∧
        ∀ m (hm : 0 < m), ∃ e, FrameOn (Q.rep (m • a)) V e ∧
          LocalFrameMap.res _ le_top (t m hm) = f^m • e := by
    obtain ⟨V,_,⟨aff,e,he⟩,mem⟩ := affine_frame (Q.line a) ⊤ x trivial
    have gen := he V le_rfl
    rw [Euler.same_open] at gen
    obtain ⟨f,hf⟩ := gen.2 (LocalFrameMap.res _ le_top s)
    exact ⟨V,mem,aff,f,Euler.basic_of_cut hs he hf.symm,
      fun m hm => ht m hm V e he f hf.symm⟩
  obtain ⟨n,hn⟩ := Euler.extend_powers (fun m => Q.rep (m • a)) t U localEq ne b
  obtain ⟨z,hz⟩ := hn (n+1) (Nat.le_succ n) (Nat.succ_pos _)
  obtain ⟨e,he,eq⟩ := ht _ (Nat.succ_pos n) U _ (cut_frame hs) 1 (one_smul _ _).symm
  rw [one_pow,one_smul] at eq
  refine ⟨n+1+1,Nat.succ_pos _,?_⟩
  rw [succ_nsmul]
  have c' := (show cuts Q ((n+1) • a) (locus _ z) from ⟨z,rfl⟩).add (show cuts Q a U from ⟨s,hs⟩)
  suffices locus _ z ∩ (U : Set X) = X.basicOpen b by rw [← this]; exact c'
  ext x
  constructor
  · rintro ⟨hx,m⟩
    have g := (generates_restrict le_top x m z).mpr hx
    change GeneratesNear _ x (LocalFrameMap.res _ _ z) at g
    rw [hz,eq] at g
    exact (generates_basic he b x).mp g
  · intro h
    have m := X.basicOpen_le b h
    refine ⟨(generates_restrict le_top x m z).mp ?_,m⟩
    change GeneratesNear _ x (LocalFrameMap.res _ _ z)
    rw [hz,eq]
    exact (generates_basic he b x).mpr h

end
end ACSP.Polarization.Finiteness
