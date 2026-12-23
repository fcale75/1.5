import ACSP.DihedralSameDivisor
import ACSP.LineDivideSection

/-! # A map killing a section with just one zero lands in every neighborhood of that zero -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap RationalValue
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {k G : Type} [Field k] [Zero G] {X Y : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : G → (Spec (CommRingCat.of k) ⟶ X)}
    {L : X.Modules} {f : Y ⟶ X}

namespace PointFrames
variable (D : PointFrames p r L) {s : Sections p L ⊤}

theorem pull_annihilates {u : Γ(L,U)} (frame : LocalFrameMap.FrameOn L U u)
    {a : Γ(X,U)} (h : (pull f L).app U (a • u) = 0) : f.app U a = 0 := by
  apply (DeckValue.gen (inverseImage_frame f frame)).1
  change f.app U a • LocalFrameMap.pullSection f L U u =
    (0 : Γ(Y,f ⁻¹ᵁ U)) • LocalFrameMap.pullSection f L U u
  rw [zero_smul,← LocalFrameMap.pull_smul]
  exact h

theorem misses_generators {s : Γ(L,⊤)} (h : (pull f L).app ⊤ s = 0) (y : Y) :
    ¬ GeneratesNear L (f y) s := by
  rintro ⟨W,j,mem,fr⟩
  have frame : LocalFrameMap.FrameOn L W (LocalFrameMap.res L j s) := by
    intro A i
    unfold LocalFrameMap.res
    rw [SectionProduct.restrict_twice]
    exact fr A i
  have z := LocalFrameMap.naturality (pull f L) j s
  rw [h,map_zero] at z
  have e : f.app W 1 = 0 :=
    pull_annihilates frame (by rw [one_smul]; exact z)
  rw [map_one] at e
  have bot := Y.basicOpen_of_isUnit (isUnit_one : IsUnit (1 : Γ(Y,f ⁻¹ᵁ W)))
  rw [e,Scheme.basicOpen_zero] at bot
  exact (show y ∉ (⊥ : Y.Opens) from fun q => q) (bot.symm ▸ (show y ∈ f ⁻¹ᵁ W from mem))

theorem generators_open (s : Γ(L,⊤)) : IsOpen {x : X | GeneratesNear L x s} := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨W,j,mem,fr⟩
  exact ⟨W,fun _ h => ⟨W,j,h,fr⟩,W.isOpen,mem⟩

theorem image_at_zero [JacobsonSpace X] (zero : D.ZeroLocus s)
    (h : (pull f L).app ⊤ s = 0) (mem : origin (r 0) ∈ U) :
    ⊤ ≤ f ⁻¹ᵁ U := by
  intro y _
  by_contra bad
  let T := ((U : Set X) ∪ {x : X | GeneratesNear L x s})ᶜ
  have closed : IsClosed T := (U.isOpen.union (generators_open s)).isClosed_compl
  have ne : T.Nonempty := ⟨f y,fun a => a.elim bad (misses_generators h y)⟩
  obtain ⟨z,hz,cl⟩ := nonempty_inter_closedPoints ne closed.isLocallyClosed
  obtain ⟨x,rfl⟩ := D.cover z cl
  by_cases e : x = 0
  · subst x
    exact hz (Or.inl mem)
  exact hz (Or.inr ((D.ev_ne x (U := ⊤) trivial s).mp (zero.2 x e)))

end PointFrames
end
end ACSP.Inversion.ProjectivePair.Cech
