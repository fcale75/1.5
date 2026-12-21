import ACSP.LocalFrameMap

/-! # Pullback carries the universal property of a local frame to the preimage -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X : Scheme.{0}} {M P : X.Modules} {U V W : X.Opens}

variable {Y : Scheme.{0}} (f : Y ⟶ X) {N : Y.Modules}

theorem fromOpen_push (h : FromOpen N (f ⁻¹ᵁ U)) :
    FromOpen ((Scheme.Modules.pushforward f).obj N) U := by
  intro V
  exact h (f ⁻¹ᵁ V)

def pullSection (M : X.Modules) (U : X.Opens) (x : Γ(M,U)) :
    Γ((Scheme.Modules.pullback f).obj M, f ⁻¹ᵁ U) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U x

theorem pulled_universal {e : Γ(M,U)} (he : FrameOn M U e) (h : FromOpen N (f ⁻¹ᵁ U)) :
    Function.Bijective (fun a : (Scheme.Modules.pullback f).obj M ⟶ N =>
      a.app (f ⁻¹ᵁ U) (pullSection f M U e)) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  let E := adj.homEquiv M N
  have eq (a : (Scheme.Modules.pullback f).obj M ⟶ N) :
      (E a).app U e = a.app (f ⁻¹ᵁ U) (pullSection f M U e) := by
    dsimp only [E]
    rw [CategoryTheory.Adjunction.homEquiv_unit]
    rfl
  simp_rw [← eq]
  exact (universal he (fromOpen_push f h)).comp E.bijective

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
