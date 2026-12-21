import ACSP.LineActionDescent

/-! # Descent starting from a sheaf locally isomorphic to the structure sheaf -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X : Scheme.{0}} {M P : X.Modules} {U V W : X.Opens}

theorem frame_iff (a : M ⟶ P) (bij : ∀ V ≤ U, Function.Bijective (a.app V))
    (e : Γ(M,U)) : FrameOn P U (a.app U e) ↔ FrameOn M U e := by
  unfold FrameOn
  apply forall_congr'
  intro V
  apply forall_congr'
  intro b
  rw [← naturality]
  unfold TensorFrame.Generator
  have eq : (fun c : Γ(X,V) => c • a.app V (res M b e)) =
      a.app V ∘ (fun c : Γ(X,V) => c • res M b e) :=
    funext fun c => (a.app_smul _ _).symm
  rw [eq]
  exact (bij V b).of_comp_iff' _

theorem frame_iso (i : M ≅ P) {e : Γ(M,U)} (h : FrameOn M U e) :
    FrameOn P U (i.hom.app U e) := by
  refine (frame_iff i.hom (fun V _ => ?_) e).mpr h
  exact ConcreteCategory.bijective_of_isIso _

def lineBundle (M : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty (M.restrict U.ι ≅ functions U.toScheme)

theorem lineBundle.free (h : lineBundle M) : locallyFreeOne M := by
  intro x
  obtain ⟨U,hx,⟨i⟩⟩ := h x
  let iso : onOpen (functions X) U ≅ onOpen M U :=
    (Scheme.Modules.pushforward U.ι).mapIso ((Scheme.Modules.restrictUnitIso U.ι) ≪≫ i.symm)
  have t := frame_iso iso (toOpen_frame (functions_frame U))
  obtain ⟨e,he⟩ := (toOpen_bijective M (le_refl U)).2
    (iso.hom.app U ((toOpen (functions X) U).app U (constantOne U)))
  refine ⟨U,hx,e,(frame_iff (toOpen M U) (fun _ a => toOpen_bijective M a) e).mp ?_⟩
  rw [he]
  exact t

variable {Y : Scheme.{0}} {f : Y ⟶ X} {G : Type} [Group G] {k : Type} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k))

def lineBundle.invariants (h : lineBundle M) (A : LineAction f M G) :
    InvariantSections p M (directImage M f) G := A.invariants p h.free

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
