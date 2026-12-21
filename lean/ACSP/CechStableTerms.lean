import ACSP.CechFirstComposition

/-! # Restricting cochains on inverse images to an invariant cover -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
open scoped Classical
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X} {k : Type} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (D : Atlas X s o)
    (M : X.Modules)
set_option maxHeartbeats 1000000

namespace Stable
local notation "P" => Scheme.Modules.pushforward s

def back (J : Finset X) : term p ((P).obj M) D J →+ term p M D J :=
  (restrict p M (region_stable D J)).toAddMonoidHom

theorem back_res {J K : Finset X} (h : J ⊆ K) (x : term p ((P).obj M) D J) :
    back p D M K (res p ((P).obj M) D h x) =
      res p M D h (back p D M J x) := by
  let g := (TopologicalSpace.Opens.map s.base).map (homOfLE (region_anti D h))
  change restrict p M (region_stable D K)
    (restrict p M (leOfHom g) x) =
    restrict p M (region_anti D h) (restrict p M (region_stable D J) x)
  erw [restrict_trans,restrict_trans]

def terms (n : ℕ) (b : group p ((P).obj M) D n) : group p M D n :=
  fun J => back p D M J.val (b J)

theorem read (n : ℕ) (J : Finset X) (b : group p ((P).obj M) D n) :
    readAt p M D n J (terms p D M n b) =
      back p D M J (readAt p ((P).obj M) D n J b) := by
  unfold readAt
  split
  · rfl
  · exact (map_zero _).symm

theorem differential (n : ℕ) (b : group p ((P).obj M) D n) :
    d p M D n (terms p D M n b) = terms p D M (n+1) (d p ((P).obj M) D n b) := by
  funext J
  change d p M D n _ J = back p D M J.val (d p ((P).obj M) D n b J)
  simp only [d_apply,map_sum,back_res,read]

theorem natural {N : X.Modules} (a : M ⟶ N) (n : ℕ) (b : group p ((P).obj M) D n) :
    terms p D N n (onTerms p D ((P).map a) n b) = onTerms p D a n (terms p D M n b) := by
  funext J
  exact (onSections_restrict p a (region_stable D J.val) (b J)).symm

theorem global (x : Γ(M,⊤)) :
    terms p D M 0 (globalMap p D ((P).obj M) x) = globalMap p D M x := by
  funext J
  exact restrict_trans p M (show s ⁻¹ᵁ region D J.val ≤ ⊤ from le_top)
    (region_stable D J.val) x

end Stable
end
end ACSP.Inversion.ProjectivePair.Cech

