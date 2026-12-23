import ACSP.SnapperMultiply
import ACSP.AmpleBySections
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion.ProjectivePair.Cech
noncomputable section
set_option maxHeartbeats 1600000
variable {X : Scheme.{0}} {M N L : X.Modules}

open LocalFrameMap PicardSystem
variable {k B : Type} [Field k] [AddCommGroup B] (p : X ⟶ Spec (CommRingCat.of k))
    (d : ℕ) (Q : PicardSystem X B)

def generated (a : B) : Prop :=
  ∀ x : X, ∃ s : Γ(Q.rep a,⊤), GeneratesNear (Q.rep a) x s

theorem generating_list [CompactSpace X] {a : B} (gen : generated Q a) :
    ∃ l : List Γ(Q.rep a,⊤), ∀ x : X, ∃ s ∈ l, ∃ V : X.Opens, x ∈ V ∧
      FrameOn (Q.rep a) V (LocalFrameMap.res _ le_top s) := by
  classical
  choose s V le mem fr using gen
  obtain ⟨J,cov⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X))
    (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,mem x⟩)
  refine ⟨J.toList.map s,fun x => ?_⟩
  obtain ⟨j,hj,m⟩ := Set.mem_iUnion₂.mp (cov (Set.mem_univ x))
  refine ⟨s j,List.mem_map.mpr ⟨j,Finset.mem_toList.mpr hj,rfl⟩,V j,m,?_⟩
  intro W h
  rw [LineAtlas.restrict_twice]
  exact fr j W h

def twist_pair (a b : B) (n : ℕ) :
    TensorPairing (Q.rep (n • a + b)) (Q.rep a) (Q.rep ((n+1) • a + b)) := by
  rw [succ_nsmul,add_right_comm (n • a) a b]
  exact Q.product _ _

theorem generated_difference [CompactSpace X] (fin : ∀ b, bounded p d (Q.rep b))
    {a : B} (gen : generated Q a) :
    ∃ r : ℕ, ∀ b : B, (fwdDiff (1:ℕ))^[r] (fun n => coherentEuler p d (Q.rep (n • a + b))) = 0 := by
  obtain ⟨l,cov⟩ := generating_list Q gen
  refine ⟨l.length,fun b => ?_⟩
  refine difference_of_sections (fun n => Q.rep (n • a + b))
    (fun s n => multiply (twist_pair Q a b n) s)
    (fun i j n => exchange _ _ (Q.line a) i j) p d (fun n => fin _) l ?_
  intro x
  obtain ⟨s,m,V,hx,fr⟩ := cov x
  exact ⟨s,m,V,hx,fun _ h _ => multiply_near _ s fr h⟩

end
end ACSP.Polarization.Snapper
